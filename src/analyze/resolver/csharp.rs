use super::*;
use crate::analyze::csharp::{
    CsharpCall, Path, Root, ELEMENT, INTERFACES, NON_NULL, NULLABLE, VALUE_TYPES,
};
use crate::analyze::join_dot;
use std::borrow::Cow;
use std::cmp::Reverse;
use std::collections::VecDeque;

const CSHARP: LanguageFamily = LanguageFamily::CSharp;

/// Namespaces that the .NET SDK imports by itself and in which projects like to put their own
/// extension methods.
const IMPLICIT_USINGS: [&str; 9] = [
    "Microsoft.AspNetCore.Builder",
    "Microsoft.AspNetCore.Hosting",
    "Microsoft.AspNetCore.Http",
    "Microsoft.AspNetCore.Routing",
    "Microsoft.Extensions.Configuration",
    "Microsoft.Extensions.DependencyInjection",
    "Microsoft.Extensions.Hosting",
    "Microsoft.Extensions.Logging",
    "System.Linq",
];

/// Up to this many full names, comparing with each is faster than building one to look up.
const MAX_COMPARED: usize = 16;

/// The keywords for types of the framework.
#[rustfmt::skip]
const ALIASES: [(&str, &str); 17] = [
    ("bool", "Boolean"), ("byte", "Byte"), ("char", "Char"), ("decimal", "Decimal"),
    ("double", "Double"), ("float", "Single"), ("int", "Int32"), ("long", "Int64"),
    ("nint", "IntPtr"), ("nuint", "UIntPtr"), ("object", "Object"), ("sbyte", "SByte"),
    ("short", "Int16"), ("string", "String"), ("uint", "UInt32"), ("ulong", "UInt64"),
    ("ushort", "UInt16"),
];

/// The C# types of the project. A type is known by its full name (``Ns.Outer.Inner`1``),
/// whatever number of files its `partial` declarations are in.
pub(super) struct CsharpTypes<'a> {
    files: &'a [ExtractedFile],
    /// Full name -> the files that declare the type.
    declared: &'a HashMap<&'a str, Vec<usize>>,
    /// The full names by their last segment.
    by_last_segment: HashMap<&'a str, Vec<&'a str>>,
    interfaces: HashSet<&'a str>,
    value_types: HashSet<&'a str>,
    /// The types that define conversions, to or from which other types may fit.
    convertible: HashSet<&'a str>,
    /// Every `global using` with the directory that it is for.
    global_usings: Vec<(&'a str, &'a RawImport)>,
    /// What each extension method returns; `None` when those of one name differ.
    extensions: HashMap<&'a str, Option<Written<'a>>>,
    /// The bases of a type and theirs, nearest first.
    bases: HashMap<&'a str, Vec<&'a str>>,
    /// The types that name a type as their base.
    derived: HashMap<&'a str, Vec<&'a str>>,
}

/// A type as written in `file` inside the type or namespace `scope`.
#[derive(Clone, Copy)]
struct Written<'a> {
    text: &'a str,
    file: usize,
    scope: &'a str,
}

/// What is known about the type of an expression.
#[derive(Clone, Copy)]
struct Type<'a> {
    /// Its name as written, without type arguments; empty when only its origin is known.
    head: &'a str,
    /// Its full name if the project declares it.
    full: Option<&'a str>,
    /// Its last type argument: what a collection, a task or a mock is about.
    arg: Option<Written<'a>>,
    nullable: bool,
    /// Whether the expression may as well have another type.
    guess: bool,
}

impl<'a> Type<'a> {
    /// Its simple name, `string` for `System.String`.
    fn name(&self) -> &'a str {
        let name = last_segment(self.head);
        let mut aliases = ALIASES.iter().filter(|_| self.full.is_none());
        aliases
            .find(|(_, full)| *full == name)
            .map_or(name, |(alias, _)| alias)
    }
}

/// How well an argument goes with a parameter, worst first.
#[derive(Clone, Copy, PartialEq, PartialOrd)]
enum Fit {
    No,
    Unknown,
    /// Anything goes with `object`.
    Object,
    /// A base type, or a type parameter.
    Loose,
    Same,
}

impl<'a> CsharpTypes<'a> {
    pub(super) fn build(
        files: &'a [ExtractedFile],
        declared: &'a HashMap<&'a str, Vec<usize>>,
    ) -> Self {
        let mut types = Self {
            files,
            declared,
            by_last_segment: HashMap::default(),
            interfaces: HashSet::default(),
            value_types: HashSet::default(),
            convertible: HashSet::default(),
            global_usings: Vec::new(),
            extensions: HashMap::default(),
            bases: HashMap::default(),
            derived: HashMap::default(),
        };
        for full in declared.keys() {
            let same = types.by_last_segment.entry(last_segment(full));
            same.or_default().push(full);
        }
        let csharp = files.iter().enumerate();
        for (i, file) in csharp.filter(|(_, file)| file.language == Language::CSharp) {
            let global = file.imports.iter().filter(|imp| imp.is_reexport);
            let global = global.map(|imp| (parent_dir(&file.path), imp));
            types.global_usings.extend(global);
            types.interfaces.extend(types_in(file, INTERFACES));
            types.value_types.extend(types_in(file, VALUE_TYPES));
            let conversions = file.defs.iter().filter(|def| {
                let ty = def.name.strip_prefix("operator ");
                ty.is_some_and(|ty| ty.starts_with(char::is_alphabetic))
            });
            let conversions = conversions.filter_map(|def| def.container.as_deref());
            types.convertible.extend(conversions);
            let extends = |def: &&RawDef| def.csharp.as_ref().is_some_and(|c| c.extends);
            for def in file.defs.iter().filter(extends) {
                let scope = def.container.as_deref().unwrap_or("");
                let members = file.member_types.get(scope);
                let text = members.and_then(|members| members.get(&def.name));
                let result = text.map(|text| Written {
                    text,
                    file: i,
                    scope,
                });
                let known = types.extensions.entry(&def.name).or_insert(result);
                if known.map(|k| k.text) != result.map(|r| r.text) {
                    *known = None;
                }
            }
        }
        let bases_of = |(&full, in_files): (&&'a str, &'a Vec<usize>)| {
            let mut bases: Vec<&str> = Vec::new();
            for &file in in_files {
                for text in files[file].class_bases.get(full).into_iter().flatten() {
                    let scope = full;
                    let base = types.find(Written { text, file, scope });
                    bases.extend(base.filter(|&base| base != full));
                }
            }
            (full, bases)
        };
        let bases: HashMap<_, _> = (declared.par_iter().map(bases_of))
            .filter(|(_, bases)| !bases.is_empty())
            .collect();
        for (full, bases) in &bases {
            for base in bases {
                types.derived.entry(base).or_default().push(full);
            }
        }
        // The map above has no fixed order.
        let derived = types.derived.values_mut();
        derived.for_each(|derived| derived.sort_unstable());
        let all_bases = |&full: &&'a str| (full, walk(full, &bases).split_off(1));
        types.bases = bases.par_iter().map(|(full, _)| all_bases(full)).collect();
        types
    }

    fn declared(&self, full: &str) -> Option<&'a str> {
        let found = self.declared.get_key_value(full);
        found.map(|(full, _)| *full)
    }

    /// The usings that apply to `file`.
    fn usings(&self, file: usize) -> impl Iterator<Item = &'a RawImport> + '_ {
        let ExtractedFile { imports, path, .. } = &self.files[file];
        let applies = |dir: &str| {
            let rest = path.strip_prefix(dir);
            dir.is_empty() || rest.is_some_and(|rest| rest.starts_with('/'))
        };
        let global = self.global_usings.iter();
        let global = global.filter(move |(dir, _)| applies(dir));
        imports.iter().chain(global.map(|(_, using)| *using))
    }

    /// The full name of a project type, found the way the compiler looks a type name up:
    /// enclosing types and namespaces from the inside out, then usings.
    fn find(&self, ty: Written) -> Option<&'a str> {
        let name = &*full_name(ty.text);
        let (first, rest) = name.split_once('.').unwrap_or((name, ""));
        let alias = || {
            let mut usings = self.usings(ty.file);
            let alias = usings.find(|u| u.kind == ImportKind::Symbol && u.local_name == first)?;
            self.declared(&join_dot(&full_name(&alias.source_hint), rest))
        };
        let Some(same) = self.by_last_segment.get(last_segment(name)) else {
            return alias();
        };
        // `outer.name`, if it is one of them.
        let within = |outer: &str| {
            if same.len() > MAX_COMPARED || outer.is_empty() || name.is_empty() {
                return self.declared(&join_dot(outer, name));
            }
            let is_it = |full: &&&str| {
                let rest = full
                    .strip_suffix(name)
                    .and_then(|full| full.strip_suffix('.'));
                rest == Some(outer)
            };
            same.iter().find(is_it).copied()
        };
        enclosing(ty.scope)
            .find_map(|scope| {
                within(scope).or_else(|| {
                    let bases = self.with_bases(self.declared(scope)?);
                    bases.skip(1).find_map(within)
                })
            })
            .or_else(alias)
            .or_else(|| {
                let usings = self.usings(ty.file);
                let usings = usings.filter(|u| u.kind != ImportKind::Symbol);
                let usings = usings.map(|u| u.source_hint.as_str());
                let mut usings = usings.chain(IMPLICIT_USINGS);
                usings.find_map(within)
            })
    }

    /// `full`, then its bases, nearest first.
    fn with_bases(&self, full: &'a str) -> impl Iterator<Item = &'a str> + '_ {
        let bases = self.bases.get(full).into_iter().flatten();
        std::iter::once(full).chain(bases.copied())
    }

    /// The types whose methods a `full` has: a class does not get those of its interfaces.
    fn with_methods(&self, full: &'a str) -> impl Iterator<Item = &'a str> + '_ {
        let is_class = !self.interfaces.contains(full);
        self.with_bases(full)
            .filter(move |ty| !(is_class && self.interfaces.contains(ty)))
    }

    /// How many directories two files share: several projects can have a type of one name, and
    /// the nearest is meant.
    fn nearness(&self, file: usize, other: usize) -> usize {
        let path = |file: usize| parent_dir(&self.files[file].path).split('/');
        let dirs = path(file).zip(path(other));
        dirs.take_while(|(a, b)| a == b).count()
    }

    /// The written type of the field, property or method `name` of `full` or of its bases, as
    /// seen from the file `from`.
    fn member(&self, full: &'a str, name: &str, from: usize) -> Option<Written<'a>> {
        self.with_bases(full).find_map(|scope| {
            let found = self.declared.get(scope)?.iter().filter_map(|&file| {
                let text = self.files[file].member_types.get(scope)?.get(name)?;
                Some(Written { text, file, scope })
            });
            found.min_by_key(|found| Reverse(self.nearness(found.file, from)))
        })
    }

    /// The type that declares the field `name` of `full`, or has such a parameter `(name)` of a
    /// primary constructor.
    fn field_owner(&self, full: &'a str, name: &str, from: usize) -> Option<&'a str> {
        let field = self.member(full, name, from);
        let field = field.or_else(|| self.member(full, &format!("({name})"), from));
        field.map(|field| field.scope)
    }

    /// `None` when the type is unknown: `dynamic`, or a type parameter by its usual name.
    fn read(&self, ty: Written<'a>) -> Option<Type<'a>> {
        let written = ty.text.trim_start_matches('~').trim();
        let text = written.trim_end_matches('?');
        let (head, arg) = if let Some(element) = text.strip_suffix(']') {
            (ELEMENT, element.rfind('[').map(|at| &element[..at]))
        } else if let Some((head, args)) = text.split_once('<') {
            (head.trim(), args.strip_suffix('>').map(last_argument))
        } else {
            (text, None)
        };
        let arg = arg.map(|text| Written { text, ..ty });
        let guess = ty.text.starts_with('~');
        if matches!(last_segment(head), "Task" | "ValueTask") && arg.is_some() {
            let result = self.read(arg?)?;
            return Some(Type { guess, ..result });
        }
        let full = self.find(Written { text, ..ty });
        if full.is_none() && (is_type_parameter(head) || head == "dynamic") {
            return None;
        }
        Some(Type {
            head,
            full,
            arg,
            nullable: text.len() < written.len(),
            guess,
        })
    }

    fn known(&self, full: &'a str) -> Type<'a> {
        Type {
            head: simple_name(full),
            full: Some(full),
            arg: None,
            nullable: false,
            guess: false,
        }
    }

    /// The type of `member` of an expression of type `ty`; `at` is the call it is written in.
    fn follow(&self, ty: Type<'a>, member: &'a str, at: Written<'a>) -> Option<Type<'a>> {
        let (name, given) = match member.split_once('<') {
            Some((name, args)) => (name, args.strip_suffix('>').map(last_argument)),
            None => (member, None),
        };
        if name == NON_NULL || name == NULLABLE {
            let nullable = name == NULLABLE;
            return Some(Type { nullable, ..ty });
        }
        // `Get<Order>()` most likely gives an `Order`, and `options.Value` or `list.First()` what
        // the type is about. So does `list.Where(...)`, as far as its elements are concerned.
        let given = given.map(|text| Written { text, ..at });
        let as_guess = |ty| Type { guess: true, ..ty };
        let likely = || self.read(given.or(ty.arg)?).map(as_guess);
        let extension = self.extensions.get(name).copied().flatten();
        let Some(full) = ty.full else {
            if name == ELEMENT {
                return self.read(ty.arg?);
            }
            let found = extension.and_then(|result| self.read(result));
            // Or else something of the framework, whatever it is.
            let (head, arg) = ("", None);
            let other = Type { head, arg, ..ty };
            return found.map(as_guess).or_else(likely).or(Some(other));
        };
        let is_nullable = ty.nullable && self.value_types.contains(full);
        if is_nullable && matches!(name, "Value" | "GetValueOrDefault") {
            let nullable = false;
            return Some(Type { nullable, ..ty });
        }
        if let Some(written) = self.member(full, name, at.file) {
            // The overload with a type parameter is the one that is given a type.
            let is_sure = given.is_none() || !written.text.starts_with('~');
            let found = self.read(written).filter(|_| is_sure);
            return found.or_else(likely);
        }
        if let Some(nested) = self.declared(&join_dot(full, &full_name(member))) {
            return Some(self.known(nested));
        }
        if ty.guess {
            return Some(ty);
        }
        let element = ty.arg.filter(|_| name == ELEMENT);
        self.read(element.or(extension).or(given)?)
    }

    /// The type of a receiver or an argument, if anything is known about it.
    fn type_of(&self, path: &'a Path, at: Written<'a>) -> Option<Type<'a>> {
        let mut members = path.members.as_slice();
        let start = match &path.root {
            Root::This | Root::Base => self.declared(at.scope).map(|full| self.known(full)),
            Root::Type(text) => self.read(Written { text, ..at }),
            Root::Unknown => None,
            Root::Name => {
                let name = members[0].split('<').next().unwrap_or("");
                let mut scopes = enclosing(at.scope).filter_map(|scope| self.declared(scope));
                if let Some(written) = scopes.find_map(|scope| self.member(scope, name, at.file)) {
                    members = &members[1..];
                    self.read(written)
                } else {
                    let mut text = String::new();
                    let found = members.iter().enumerate().find_map(|(i, member)| {
                        text = join_dot(&text, member);
                        Some((i, self.find(Written { text: &text, ..at })?))
                    });
                    members = &members[found.map_or(1, |(i, _)| i + 1)..];
                    // Neither a member nor a type of the project: it is the framework's.
                    let other = Type {
                        head: "",
                        full: None,
                        ..self.known(name)
                    };
                    Some(found.map_or(other, |(_, full)| self.known(full)))
                }
            }
        };
        let mut members = members.iter();
        members.try_fold(start?, |ty, member| {
            let next = self.follow(ty, member, at)?;
            let guess = ty.guess || next.guess;
            Some(Type { guess, ..next })
        })
    }

    /// How well an argument of type `arg` goes with a parameter of type `param`.
    fn fit(&self, arg: Option<Type<'a>>, param: Written<'a>) -> Fit {
        let Some(arg) = arg else {
            return Fit::Unknown;
        };
        // A type parameter becomes the type of the argument.
        let Some(param) = self.read(param) else {
            return Fit::Loose;
        };
        let (given, wanted) = (arg.name(), param.name());
        let element = |ty: Type<'a>| ty.arg.map(|arg| arg.text);
        let converts = |full: Option<&str>| full.is_some_and(|f| self.convertible.contains(f));
        let is_value = is_value(given) || arg.full.is_some_and(|f| self.value_types.contains(f));
        // Even a nullable value converts to these.
        let boxes = match param.full {
            Some(full) => self.interfaces.contains(full),
            None => matches!(wanted, "Enum" | "ValueType"),
        };
        let same_null = arg.nullable == param.nullable || !is_value;
        let fit = match (arg.full, param.full) {
            _ if wanted == "object" && given != wanted => Fit::Object,
            _ if given.is_empty() => Fit::Unknown,
            _ if arg.nullable && !param.nullable && is_value && !boxes => Fit::No,
            (Some(a), Some(b)) if a == b && same_null => Fit::Same,
            (Some(a), Some(b)) if self.with_bases(a).any(|a| a == b) => Fit::Loose,
            _ if converts(arg.full) || converts(param.full) => Fit::Unknown,
            (_, Some(_)) => Fit::No,
            (None, None) if given == wanted && element(arg) != element(param) => Fit::Unknown,
            (None, None) if given == wanted && same_null => Fit::Same,
            (None, None) if given == wanted => Fit::Loose,
            _ if is_keyword(wanted) && !(is_number(given) && is_number(wanted)) => Fit::No,
            _ => Fit::Unknown,
        };
        if fit == Fit::No && arg.guess {
            Fit::Unknown
        } else {
            fit
        }
    }
}

/// A call and where it is.
#[derive(Clone, Copy)]
struct Call<'a> {
    name: &'a str,
    csharp: &'a CsharpCall,
    at: Written<'a>,
}

impl<'a> ResolverCtx<'a> {
    pub(super) fn resolve_csharp_call(
        &self,
        site: &CallSite<'a>,
        csharp: &'a CsharpCall,
    ) -> Resolution {
        let types = self.csharp;
        let call = Call {
            name: &site.call.callee_name,
            csharp,
            at: written(site, csharp),
        };
        let Some(path) = &csharp.receiver else {
            return (self.csharp_unqualified(site, call), false);
        };
        if site.call.is_constructor_call {
            return (self.csharp_constructors(path, call), false);
        }
        if path.root == Root::Base && path.members.is_empty() {
            let own = types.declared(&csharp.scope).into_iter();
            let bases = own.flat_map(|own| types.with_methods(own).skip(1));
            return (self.csharp_methods(bases, call), false);
        }
        let Some(ty) = types.type_of(path, call.at) else {
            return (self.csharp_guess(call), false);
        };
        let own = ty.full.into_iter();
        let hits = self.csharp_methods(own.flat_map(|full| types.with_methods(full)), call);
        let indices: Vec<usize> = hits.iter().map(|hit| hit.0).collect();
        if self.fitting(&indices, call, None).is_empty() {
            let extensions = self.csharp_extensions(ty, call);
            let is_sure = extensions.iter().any(|hit| hit.1 == Confidence::Exact);
            if hits.is_empty() || is_sure {
                // `Console.WriteLine` rather than `.WriteLine` when the type itself is written.
                let is_static = path.root == Root::Name && path.members.len() == 1;
                return (extensions, is_static && ty.head.is_empty());
            }
        }
        let mut hits = self.with_csharp_overrides(hits);
        if ty.guess {
            hits.iter_mut()
                .for_each(|hit| hit.1 = Confidence::Heuristic);
        }
        (hits, false)
    }

    /// What `found` left unresolved may call a delegate: the methods kept in the field `Run` for
    /// `x.Run()`, unless `x` is known to have none, and in the place read for `x.Run.Invoke()`.
    pub(super) fn or_stored_in_csharp(
        &self,
        site: &CallSite<'a>,
        csharp: &'a CsharpCall,
        found: Resolution,
    ) -> Resolution {
        if found.1 || !found.0.is_empty() || site.call.is_constructor_call {
            return found;
        }
        let (slot, object) = match &csharp.place {
            Some((slot, object)) => (slot.clone(), Some(object)),
            None => {
                let name = site.call.callee_name.clone();
                (Slot::Field(name), csharp.receiver.as_ref())
            }
        };
        let stored = self.stored.get().map(|stored| stored.of(CSHARP));
        if !stored.is_some_and(|stored| stored.contains_key(&slot)) {
            return found;
        }
        let slots = match &slot {
            Slot::Field(name) => match self.csharp_field(object, name, written(site, csharp)) {
                Some(Some(owner)) => {
                    let owners = self.csharp.with_bases(owner);
                    owners.map(|ty| Slot::Field(join_dot(ty, name))).collect()
                }
                Some(None) => return found,
                None => vec![slot],
            },
            _ => vec![slot],
        };
        let stored = distinct(slots.iter().flat_map(|slot| self.functions_in(site, slot)));
        let stored = stored.into_iter().map(|i| (i, Confidence::Heuristic));
        (stored.collect(), false)
    }

    /// The type that declares the field `name` of `object`, or else of the enclosing types.
    /// `Some(None)` if there is none, `None` if the type of `object` is not known.
    fn csharp_field(
        &self,
        object: Option<&'a Path>,
        name: &str,
        at: Written<'a>,
    ) -> Option<Option<&'a str>> {
        let types = self.csharp;
        let field = |full| types.field_owner(full, name, at.file);
        let object = object.filter(|o| o.root != Root::Name || !o.members.is_empty());
        let Some(object) = object else {
            let mut scopes = enclosing(at.scope).filter_map(|scope| types.declared(scope));
            return Some(scopes.find_map(field));
        };
        let ty = types.type_of(object, at)?;
        let owner = ty.full.and_then(field);
        (owner.is_some() || !ty.guess).then_some(owner)
    }

    /// Where `method` is kept when it is given to `slot`: the field of any type, and that of the
    /// type that declares it, if known.
    pub(super) fn csharp_slots(
        &self,
        site: &CallSite<'a>,
        method: &'a CsharpCall,
        slot: &Slot,
    ) -> Vec<Slot> {
        let at = written(site, method);
        let object = method.group.as_ref();
        let (owner, name) = match slot {
            Slot::Element(_) => return vec![slot.clone()],
            Slot::Field(name) => (self.csharp_field(object, name, at).flatten(), name.clone()),
            Slot::Position(arg, k) => {
                let field = object.and_then(|object| self.csharp_field_given(object, arg, *k, at));
                let Some((owner, name)) = field else {
                    return Vec::new();
                };
                (Some(owner), name)
            }
        };
        let owned = owner.map(|owner| Slot::Field(join_dot(owner, &name)));
        owned.into_iter().chain([Slot::Field(name)]).collect()
    }

    /// The field that the constructor of `ty` most likely keeps an argument in, by the usual names,
    /// and the type that declares it. The argument is called `arg`, or is the `k`th of `arg`.
    fn csharp_field_given(
        &self,
        ty: &'a Path,
        arg: &str,
        k: usize,
        at: Written<'a>,
    ) -> Option<(&'a str, String)> {
        let types = self.csharp;
        let ty = types.type_of(ty, at)?;
        // Of a type that is not found, only the name is known.
        let same = types.by_last_segment.get(last_segment(ty.head));
        let full = match (ty.full, same.map_or(&[][..], Vec::as_slice)) {
            (Some(full), _) | (None, &[full]) => full,
            _ => return None,
        };
        let constructors = self.methods_named(CSHARP, full, simple_name(full)).iter();
        let mut constructors = constructors.filter_map(|&i| self.csharp_def(i));
        let param = match arg.parse() {
            Ok(count) => constructors
                .find(|def| (def.args.0..=def.args.1).contains(&count))
                .and_then(|def| def.names.get(k))?,
            Err(_) => arg,
        };
        let mut chars = param.chars();
        let first = chars.next().into_iter().flat_map(char::to_uppercase);
        let names = [
            format!("_{param}"),
            first.chain(chars).collect(),
            param.to_string(),
        ];
        let mut names = names.into_iter();
        names.find_map(|name| Some((types.field_owner(full, &name, at.file)?, name)))
    }

    /// `F()`: a local function, or a method of the enclosing types or of a `using static`.
    fn csharp_unqualified(&self, site: &CallSite<'a>, call: Call<'a>) -> Vec<(usize, Confidence)> {
        let types = self.csharp;
        let local = self.same_file_in_scope(site);
        if !local.is_empty() {
            return tag_matches(local, Confidence::Exact);
        }
        let scopes = enclosing(call.at.scope).filter_map(|scope| types.declared(scope));
        let usings = types.usings(site.file_idx);
        let statics = usings.filter(|u| u.kind == ImportKind::Glob);
        let statics = statics.filter_map(|u| types.declared(&u.source_hint));
        let all = (scopes.chain(statics)).flat_map(|ty| types.with_methods(ty));
        self.with_csharp_overrides(self.csharp_methods(all, call))
    }

    /// The methods that `call` can mean in the first of `types` that has any.
    fn csharp_methods(
        &self,
        types: impl Iterator<Item = &'a str>,
        call: Call<'a>,
    ) -> Vec<(usize, Confidence)> {
        if self.named(CSHARP, call.name).is_empty() {
            return Vec::new();
        }
        // A type's own name is that of its constructors.
        let types = types.filter(|ty| simple_name(ty) != call.name);
        self.csharp_overloads(types.map(|ty| (ty, call.name)), call)
    }

    fn csharp_overloads(
        &self,
        methods: impl Iterator<Item = (&'a str, &'a str)>,
        call: Call<'a>,
    ) -> Vec<(usize, Confidence)> {
        let mut unfit = Vec::new();
        for (ty, name) in methods {
            let hits = self.methods_named(CSHARP, ty, name).iter().copied();
            let hits: Vec<usize> = hits.filter(|&i| self.takes(i, call, false)).collect();
            let best = self.best_overloads(&hits, call, None);
            if !best.is_empty() {
                return tag_matches(best, Confidence::Exact);
            }
            if unfit.is_empty() {
                unfit = hits;
            }
        }
        // The arguments may convert in some way that is not known here.
        tag_matches(self.nearest(&unfit, call), Confidence::Heuristic)
    }

    /// Drops the copies of a method that other projects have in a type of the same name.
    fn nearest(&self, hits: &[usize], call: Call<'a>) -> Vec<usize> {
        if hits.len() < 2 {
            return hits.to_vec();
        }
        let mut nearest = HashMap::default();
        for &i in hits {
            let info = &self.indexed[i];
            let signature = info
                .csharp
                .as_ref()
                .map(|c| (&c.params, c.args, c.type_params));
            let near = self.csharp.nearness(info.file_idx, call.at.file);
            let known = nearest
                .entry((info.container, signature))
                .or_insert((near, Vec::new()));
            if near > known.0 {
                *known = (near, Vec::new());
            }
            if near == known.0 {
                known.1.push(i);
            }
        }
        nearest.into_values().flat_map(|(_, hits)| hits).collect()
    }

    /// Whether `call` can mean the method `i`, going by the number of arguments. An extension
    /// method called `on_value` takes the receiver as its first one.
    fn takes(&self, i: usize, call: Call, on_value: bool) -> bool {
        self.csharp_def(i).is_some_and(|def| {
            if call.csharp.group.is_some() {
                // Any overload, but no property, which is never called, nor a guess.
                return !on_value && def.args.0 <= def.args.1 && !def.is_explicit;
            }
            let args = call.csharp.args.len() + usize::from(on_value && def.extends);
            let given = call.csharp.type_args;
            (def.args.0..=def.args.1).contains(&args)
                // Without arguments, there is nothing to infer type arguments from.
                && (given == def.type_params || given == 0 && def.args.1 > 0)
                && !def.is_explicit
        })
    }

    /// Those of `hits` that can take the arguments going by their types, as far as those are
    /// known, and how well each argument fits. The first argument of an extension method called on
    /// a value is the `receiver`.
    fn fitting(
        &self,
        hits: &[usize],
        call: Call<'a>,
        receiver: Option<Option<Type<'a>>>,
    ) -> Vec<(usize, Vec<Fit>)> {
        if hits.is_empty() {
            return Vec::new();
        }
        let args = call.csharp.args.iter();
        let args = args.map(|arg| self.csharp.type_of(arg, call.at));
        let args: Vec<_> = receiver.into_iter().chain(args).collect();
        let fits = self.nearest(hits, call).into_iter().map(|i| {
            let fit = |(k, arg): (usize, &Option<Type<'a>>)| {
                let param = self.csharp_param(i, k);
                param.map_or(Fit::Unknown, |param| self.csharp.fit(*arg, param))
            };
            (i, args.iter().enumerate().map(fit).collect())
        });
        fits.filter(|(_, fits): &(_, Vec<Fit>)| !fits.contains(&Fit::No))
            .collect()
    }

    /// Drops the overloads that the compiler would not choose: another one is as good for every
    /// argument, and better for one or free of optional parameters.
    fn best_overloads(
        &self,
        hits: &[usize],
        call: Call<'a>,
        receiver: Option<Option<Type<'a>>>,
    ) -> Vec<usize> {
        let fitting = self.fitting(hits, call, receiver);
        let param = |i: usize, k: usize| self.csharp_param(i, k).map(|param| param.text);
        let is_plain = |def: &CsharpDef| {
            def.args.0 == def.args.1 && !call.csharp.has_names && call.csharp.group.is_none()
        };
        let beats = |(a, fits): &(usize, Vec<Fit>), (b, others): &(usize, Vec<Fit>)| {
            let (Some(def), Some(other)) = (self.csharp_def(*a), self.csharp_def(*b)) else {
                return false;
            };
            let mut better = is_plain(def) && !is_plain(other);
            let mut pairs = fits.iter().zip(others).enumerate();
            let as_good = pairs.all(|(k, (fit, other))| {
                better |= fit > other;
                // A receiver of unknown type does not tell overloads apart.
                let is_unknown = k == 0 && matches!(receiver, Some(None));
                *fit == Fit::Same
                    || (*fit, *other) == (Fit::Loose, Fit::Object)
                    || is_unknown
                    || param(*a, k) == param(*b, k)
            });
            as_good && better
        };
        let best = fitting
            .iter()
            .filter(|a| !fitting.iter().any(|b| beats(b, a)));
        best.map(|&(i, _)| i).collect()
    }

    fn csharp_def(&self, i: usize) -> Option<&'a CsharpDef> {
        self.indexed[i].csharp.as_ref()
    }

    /// The type of the `k`th parameter of the method `i`.
    fn csharp_param(&self, i: usize, k: usize) -> Option<Written<'a>> {
        let info = &self.indexed[i];
        Some(Written {
            text: self.csharp_def(i)?.params.get(k)?,
            file: info.file_idx,
            scope: info.container.unwrap_or(""),
        })
    }

    fn csharp_constructors(&self, path: &'a Path, call: Call<'a>) -> Vec<(usize, Confidence)> {
        let types = self.csharp;
        let class = match &path.root {
            Root::This => types.declared(call.at.scope),
            // Only a class has constructors, and it comes first.
            Root::Base => types.with_bases(call.at.scope).nth(1),
            Root::Type(text) => types.find(Written { text, ..call.at }),
            _ => None,
        };
        let constructors = class.into_iter().map(|full| (full, simple_name(full)));
        self.csharp_overloads(constructors, call)
    }

    /// Extension methods in scope that take a `ty` as their `this`.
    fn csharp_extensions(&self, ty: Type<'a>, call: Call<'a>) -> Vec<(usize, Confidence)> {
        let (mut exact, mut likely) = (Vec::new(), Vec::new());
        for &i in self.named(CSHARP, call.name) {
            let extends = self.csharp_def(i).is_some_and(|def| def.extends);
            let class = self.indexed[i].container.unwrap_or("");
            if extends && self.takes(i, call, true) && self.csharp_in_scope(class, call.at) {
                let this = self.csharp_param(i, 0);
                match this.map(|this| self.csharp.fit(Some(ty), this)) {
                    Some(Fit::Loose | Fit::Same) => exact.push(i),
                    Some(Fit::Unknown | Fit::Object) => likely.push(i),
                    _ => {}
                }
            }
        }
        let best = |hits: &[usize]| self.best_overloads(hits, call, Some(Some(ty)));
        let hits = best(&exact);
        if hits.is_empty() || ty.guess {
            exact.extend(likely);
            let mut hits = best(&exact);
            if hits.len() > MAX_HEURISTIC_TARGETS {
                hits = self.best_overloads(&exact, call, Some(None));
            }
            return capped_heuristic(hits.into_iter());
        }
        tag_matches(hits, Confidence::Exact)
    }

    /// Whether the extension methods of `class` can be called at `at` without its name.
    fn csharp_in_scope(&self, class: &str, at: Written<'a>) -> bool {
        let namespace = class.rsplit_once('.').map_or("", |(outer, _)| outer);
        let mut usings = self.csharp.usings(at.file);
        IMPLICIT_USINGS.contains(&namespace)
            || enclosing(at.scope).any(|scope| scope == namespace)
            || usings.any(|u| match u.kind {
                ImportKind::Module => u.source_hint == namespace,
                ImportKind::Glob => u.source_hint == class,
                ImportKind::Symbol => false,
            })
    }

    /// Any method of the call's name, for a receiver of unknown type.
    fn csharp_guess(&self, call: Call<'a>) -> Vec<(usize, Confidence)> {
        if matches!(call.name, "ToString" | "Equals" | "GetHashCode" | "GetType") {
            return Vec::new();
        }
        let named = self.named(CSHARP, call.name).iter().copied();
        let is_method = |&i: &usize| self.indexed[i].kind == SymbolKind::Method;
        let is_constructor = |&i: &usize| {
            let class = self.indexed[i].container;
            class.is_some_and(|class| simple_name(class) == call.name)
        };
        let (extensions, own): (Vec<usize>, Vec<usize>) = named
            .filter(|i| is_method(i) && !is_constructor(i) && self.takes(*i, call, true))
            .partition(|&i| self.csharp_def(i).is_some_and(|def| def.extends));
        let own = self.fitting(&own, call, None).into_iter();
        let hits = own.chain(self.fitting(&extensions, call, Some(None)));
        capped_heuristic(hits.map(|(i, _)| i))
    }

    /// `hits`, and as guesses what implements those that are only declared.
    fn with_csharp_overrides(
        &self,
        mut tagged: Vec<(usize, Confidence)>,
    ) -> Vec<(usize, Confidence)> {
        for k in 0..tagged.len() {
            let i = tagged[k].0;
            if self.csharp_def(i).is_some_and(|def| !def.has_body) {
                let mut memo = self.csharp_overrides.borrow_mut();
                let found = memo.entry(i).or_insert_with(|| self.csharp_overrides_of(i));
                tagged.extend(found.iter().map(|&i| (i, Confidence::Heuristic)));
            }
        }
        tagged
    }

    /// The methods that implement or override `i`, unless there are too many to be of use.
    fn csharp_overrides_of(&self, i: usize) -> Vec<usize> {
        let info = &self.indexed[i];
        let (Some(class), Some(def)) = (info.container, self.csharp_def(i)) else {
            return Vec::new();
        };
        let name = last_segment(&info.qualified_name);
        let derived = walk(class, &self.csharp.derived).into_iter().skip(1);
        let own = derived.flat_map(|ty| self.methods_named(CSHARP, ty, name));
        let overrides = own.copied().filter(|&i2| {
            let fits = |k| {
                let given = self.csharp_param(i2, k).and_then(|p| self.csharp.read(p));
                let wanted = self.csharp_param(i, k);
                wanted.is_none_or(|wanted| self.csharp.fit(given, wanted) != Fit::No)
            };
            let other = self.csharp_def(i2);
            other.is_some_and(|other| other.has_body && other.args == def.args)
                && (0..def.params.len()).all(fits)
        });
        let found = capped_heuristic(overrides);
        found.into_iter().map(|(i, _)| i).collect()
    }
}

/// Where the types in `csharp` are written.
fn written<'a>(site: &CallSite<'a>, csharp: &'a CsharpCall) -> Written<'a> {
    Written {
        text: "",
        file: site.file_idx,
        scope: &csharp.scope,
    }
}

/// `start`, then what `next` leads to from there, nearest first and each once.
fn walk<'a>(start: &'a str, next: &HashMap<&'a str, Vec<&'a str>>) -> Vec<&'a str> {
    let mut found = vec![start];
    if !next.contains_key(start) {
        return found;
    }
    let mut queue = VecDeque::from([start]);
    let mut seen = HashSet::from_iter([start]);
    while let Some(full) = queue.pop_front() {
        for &other in next.get(full).into_iter().flatten() {
            if seen.insert(other) {
                found.push(other);
                queue.push_back(other);
            }
        }
    }
    found
}

/// `A.B.C`, `A.B`, `A` and the empty global namespace.
fn enclosing(scope: &str) -> impl Iterator<Item = &str> {
    let outer = std::iter::successors(Some(scope), |scope| Some(scope.rsplit_once('.')?.0));
    outer.filter(|s| !s.is_empty()).chain([""])
}

fn last_segment(name: &str) -> &str {
    name.rsplit('.').next().unwrap_or(name)
}

/// `C` for ``A.B.C`1``.
fn simple_name(full: &str) -> &str {
    last_segment(full).split('`').next().unwrap_or(full)
}

/// ``A.B`2.C`` for `A.B<X, Y>.C?`.
fn full_name(text: &str) -> Cow<'_, str> {
    let text = text.trim().trim_end_matches('?');
    if !text.contains('<') {
        return text.into();
    }
    let (mut name, mut depth, mut args) = (String::new(), 0, 1);
    for c in text.chars() {
        match c {
            '<' | '(' | '[' => depth += 1,
            '>' | ')' | ']' => {
                depth -= 1;
                if c == '>' && depth == 0 {
                    name.push_str(&format!("`{args}"));
                    args = 1;
                }
            }
            ',' if depth == 1 => args += 1,
            c if depth == 0 && !c.is_whitespace() => name.push(c),
            _ => {}
        }
    }
    name.into()
}

/// `B<C, D>` of `A, B<C, D>`.
fn last_argument(args: &str) -> &str {
    let mut depth = 0;
    let comma = args.char_indices().rev().find(|&(_, c)| {
        match c {
            '>' | ')' | ']' => depth += 1,
            '<' | '(' | '[' => depth -= 1,
            _ => {}
        }
        c == ',' && depth == 0
    });
    args[comma.map_or(0, |(at, _)| at + 1)..].trim()
}

/// `T`, `T1`, `TValue` or `K`, by convention.
fn is_type_parameter(head: &str) -> bool {
    if head.len() == 1 {
        return head.starts_with(char::is_uppercase);
    }
    let rest = head.strip_prefix('T');
    rest.is_some_and(|rest| {
        rest.starts_with(|c: char| c.is_ascii_uppercase() || c.is_ascii_digit())
    })
}

/// `int`, `string` and the like: C# has no other lowercase types.
fn is_keyword(head: &str) -> bool {
    head.starts_with(|c: char| c.is_ascii_lowercase())
}

fn is_number(head: &str) -> bool {
    is_keyword(head) && !matches!(head, "string" | "bool" | "object")
}

/// Common types whose `T?` does not convert to `T`.
#[rustfmt::skip]
fn is_value(head: &str) -> bool {
    is_number(head) || matches!(head,
        "bool" | "DateOnly" | "DateTime" | "DateTimeOffset" | "Guid" | "TimeOnly" | "TimeSpan")
}
