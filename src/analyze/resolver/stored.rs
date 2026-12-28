//! Calls through a function that is kept as a value: in a field, a table or a variable.

use super::*;

/// With more functions than this in one place, a call through it says too little to show them.
const MAX_STORED_TARGETS: usize = 64;

/// The functions kept in each field and table of the project, whatever object or type it belongs
/// to: `(file that puts it there, function)` in order, and once more for the `shared_key`.
pub(super) type StoredFunctions = ByFamily<HashMap<Slot, Vec<(usize, usize)>>>;

/// Comes after every file index.
const ANY_FILE: usize = usize::MAX;

impl<'a> ResolverCtx<'a> {
    /// Where file `file_idx` stores which functions.
    pub(super) fn functions_stored_by(
        &self,
        file_idx: usize,
        enclosing: &EnclosingTable,
    ) -> Vec<(Slot, usize)> {
        let mut found = Vec::new();
        for (slot, function) in &self.files[file_idx].stored {
            let caller = find_enclosing_def(enclosing, function.byte);
            // Never a guess by name alone: most of these are plain values, not functions.
            let site = self.call_site(file_idx, function, caller);
            let mut hits = self
                .resolve_known(&site)
                .map_or(Vec::new(), |(hits, _)| hits);
            if matches!(function.qualifier.as_deref(), Some("self" | "cls" | "this")) {
                // What the class does not have was guessed from the methods of others.
                hits.retain(|&(i, confidence)| {
                    let info = &self.indexed[i];
                    let is_own = info.file_idx == file_idx && info.container == site.container;
                    confidence == Confidence::Exact || is_own
                });
            }
            if hits.is_empty() && site.family == LanguageFamily::CCpp {
                // A header only declares what another `.c` file defines.
                hits.extend(self.only_ccpp_function(&site));
            }
            if hits.is_empty() {
                continue;
            }
            let slots = match (&function.csharp, slot) {
                (Some(method), _) => self.csharp_slots(&site, method, slot),
                (_, Slot::Position(ty, at)) => self.fields_at(file_idx, ty, *at),
                _ => vec![slot.clone()],
            };
            for (target, _) in hits {
                found.extend(slots.iter().map(|slot| (slot.clone(), target)));
            }
        }
        found
    }

    /// The function that `site` names, if a single one in the project is called that.
    fn only_ccpp_function(&self, site: &CallSite) -> Option<(usize, Confidence)> {
        let name = &site.call.callee_name;
        let functions = self.named(site.family, name).iter().filter(|&&i| {
            let info = &self.indexed[i];
            let is_global = info.is_package_level() && info.module_scope.is_empty();
            // What is in a header is found by including it.
            let extension = info.file_path.rsplit('.').next().unwrap_or("");
            is_global && info.is_exported && !extension.starts_with(['h', 'H'])
        });
        let mut functions = functions.filter(|_| site.call.qualifier.is_none());
        let only = functions.next().filter(|_| functions.next().is_none());
        only.map(|&i| (i, Confidence::Heuristic))
    }

    /// The field at position `at` of the type `ty`: of the one in this file, or else of any.
    fn fields_at(&self, file_idx: usize, ty: &str, at: usize) -> Vec<Slot> {
        let file = &self.files[file_idx];
        if let Some(fields) = file.type_fields.get(ty) {
            return fields
                .get(at)
                .cloned()
                .map(Slot::Field)
                .into_iter()
                .collect();
        }
        let family = file.language.family();
        let mut known = self.fields_by_position.borrow_mut();
        let slots = known
            .entry((family, ty.to_string(), at))
            .or_insert_with(|| {
                let declaring = self.by_type_fields.of(family).get(ty).into_iter().flatten();
                let fields = declaring.filter_map(|&f| self.files[f].type_fields[ty].get(at));
                let fields: HashSet<&String> = fields.collect();
                fields.into_iter().cloned().map(Slot::Field).collect()
            });
        slots.clone()
    }

    /// Under what the functions in `slot` are found from other files than `file_idx`: all of them,
    /// or in Go only those of its package if the name is private.
    pub(super) fn shared_key(&self, file_idx: usize, slot: &Slot) -> usize {
        let package = match slot {
            Slot::Field(name) | Slot::Element(name) => self.go_private_package(file_idx, name),
            Slot::Position(..) => None,
        };
        package.map_or(ANY_FILE, |package| ANY_FILE - 1 - package)
    }

    /// The functions that `slot` may hold. A table is looked for in this file first.
    pub(super) fn functions_in(&self, site: &CallSite, slot: &Slot) -> Vec<usize> {
        let stored = self.stored.get().and_then(|s| s.of(site.family).get(slot));
        let stored = stored.map_or(&[][..], Vec::as_slice);
        let from = |file_idx: usize| {
            let start = stored.partition_point(|&(f, _)| f < file_idx);
            let end = stored.partition_point(|&(f, _)| f <= file_idx);
            &stored[start..end]
        };
        let is_table = matches!(slot, Slot::Element(_));
        let own = Some(from(site.file_idx)).filter(|own| is_table && !own.is_empty());
        let functions = own.unwrap_or_else(|| from(self.shared_key(site.file_idx, slot)));
        if functions.is_empty() || !self.go_may_use(site, slot) {
            return Vec::new();
        }
        distinct(functions.iter().map(|&(_, target)| target))
    }

    /// What a call through a table or a parenthesized field leads to, or one of a variable that
    /// was read from either.
    pub(super) fn resolve_stored_call(&self, site: &CallSite) -> Option<Resolution> {
        let call = site.call;
        let mut is_assigned = false;
        let hits = if let Some(slot) = &call.slot {
            self.functions_in(site, slot)
        } else if call.qualifier.is_none() && !call.is_method_call {
            let held = self.file_indexes[site.file_idx]
                .held
                .get(&*call.callee_name);
            let held = held.map_or(&[][..], Vec::as_slice);
            let before = held.partition_point(|(_, held)| held.range.start <= call.byte);
            let held = held[..before].iter().rev();
            let held = held.take_while(|&&(last_end, _)| last_end > call.byte);
            let held = held.map(|&(_, held)| held);
            let held = held.filter(|held| held.range.contains(&call.byte));
            let held = held.take(MAX_STORED_TARGETS);
            // A variable is often read from the same place again and again.
            let held = held.inspect(|held| is_assigned |= held.is_assigned);
            let slots: HashSet<&Slot> = held.map(|held| &held.slot).collect();
            distinct((slots.into_iter()).flat_map(|slot| self.functions_in(site, slot)))
        } else {
            Vec::new()
        };
        if hits.is_empty() && call.slot.is_none() {
            return None;
        }
        // `let run = () => {}; if (c.run) run = c.run; run()` may still call the first one.
        let mut defaults = match call.slot {
            None => self.resolve_known(site).unwrap_or_default().0,
            Some(_) => Vec::new(),
        };
        defaults.retain(|&(i, confidence)| {
            let is_nested = self.indexed[i].lexical_parent_range.is_some();
            confidence == Confidence::Exact && (is_assigned || is_nested)
        });
        let is_new = |i: &usize| defaults.iter().all(|(known, _)| known != i);
        let guesses = hits.into_iter().filter(is_new);
        let guesses: Vec<_> = guesses.map(|i| (i, Confidence::Heuristic)).collect();
        defaults.extend(guesses);
        Some((defaults, false))
    }

    /// Adds the functions kept in fields called `f` to the guesses for `x.f()`.
    pub(super) fn or_stored_in_field(
        &self,
        site: &CallSite,
        mut hits: Vec<(usize, Confidence)>,
    ) -> Resolution {
        // In Lua, when too many methods are called `f` to guess from, the few functions stored in
        // such fields are not likelier.
        let methods = self.named(site.family, &site.call.callee_name).iter();
        let mut methods = methods.filter(|&&i| self.indexed[i].kind == SymbolKind::Method);
        if site.family == LanguageFamily::Lua
            && hits.is_empty()
            && methods.nth(MAX_HEURISTIC_TARGETS).is_some()
        {
            return (hits, false);
        }
        // In Rust `x.f()` only calls methods.
        if site.call.is_method_call && site.family != LanguageFamily::Rust {
            for i in self.functions_in(site, &Slot::Field(site.call.callee_name.clone())) {
                if hits.iter().all(|&(hit, _)| hit != i) {
                    hits.push((i, Confidence::Heuristic));
                }
            }
        }
        (hits, false)
    }
}

/// `functions` without repetitions, or none of them if there are too many.
pub(super) fn distinct(functions: impl Iterator<Item = usize>) -> Vec<usize> {
    let mut hits = Vec::new();
    for i in functions {
        if !hits.contains(&i) {
            hits.push(i);
        }
        if hits.len() > MAX_STORED_TARGETS {
            return Vec::new();
        }
    }
    hits
}
