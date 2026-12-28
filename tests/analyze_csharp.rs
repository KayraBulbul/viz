use std::fs;
use tempfile::TempDir;
use viz::schema::Confidence::{self, Exact, External, Heuristic};
use viz::schema::{Edge, Graph, Node, SymbolKind};
use viz::{scan_project, ScanOptions};

/// Writes `(path, source)` files into a temp project and scans it.
fn scan(files: &[(&str, &str)]) -> (TempDir, Graph) {
    let dir = TempDir::new().expect("temp dir");
    for (path, source) in files {
        let path = dir.path().join(path);
        fs::create_dir_all(path.parent().expect("parent")).expect("create dir");
        fs::write(path, source).expect("write file");
    }
    let options = ScanOptions {
        use_cache: false,
        cache_dir: None,
    };
    let graph = scan_project(dir.path(), &options).expect("scan succeeds");
    (dir, graph)
}

fn find_node<'a>(graph: &'a Graph, file: &str, name: &str) -> &'a Node {
    (graph.nodes.iter())
        .find(|n| n.file.as_deref() == Some(file) && (n.qualified_name == name || n.name == name))
        .unwrap_or_else(|| {
            panic!(
                "node {file}::{name} not found; available: {:?}",
                labels(graph)
            )
        })
}

/// `file::qualified_name`, followed by the parameter list when overloads share that name:
/// `a.cs::Store.Save(int id)`. File-level code is `file::<module>`.
fn label(graph: &Graph, node: &Node) -> String {
    let file = node.file.as_deref().unwrap_or_default();
    if node.name == "<module>" {
        return format!("{file}::<module>");
    }
    let overloads = graph
        .nodes
        .iter()
        .filter(|n| n.file == node.file && n.qualified_name == node.qualified_name);
    let mut label = format!("{file}::{}", node.qualified_name);
    if overloads.count() > 1 {
        let start = node.signature.find('(').expect("parameter list");
        let end = node.signature.find(')').expect("parameter list");
        label.push_str(&node.signature[start..=end]);
    }
    label
}

fn labels(graph: &Graph) -> Vec<String> {
    let own = graph.nodes.iter().filter(|n| !n.external);
    own.map(|n| label(graph, n)).collect()
}

/// Asserts every edge leaving `caller`, in any order. An external callee is written as its id, or
/// as `ext::*` where only its being external matters.
#[track_caller]
fn assert_calls(graph: &Graph, caller: &str, expected: &[(&str, Confidence)]) {
    let caller_node = (graph.nodes.iter())
        .find(|n| !n.external && label(graph, n) == caller)
        .unwrap_or_else(|| panic!("{caller} not found; available: {:?}", labels(graph)));
    let mut actual: Vec<(String, Confidence)> = (graph.edges.iter())
        .filter(|e| e.caller_id == caller_node.id)
        .map(|e| {
            let id = e.callee_id.as_str();
            let callee = match graph.nodes.iter().find(|n| n.id == id && !n.external) {
                Some(node) => label(graph, node),
                None if expected.iter().any(|(name, _)| *name == id) => id.to_string(),
                None => "ext::*".to_string(),
            };
            (callee, e.confidence)
        })
        .collect();
    let mut expected: Vec<(String, Confidence)> = (expected.iter())
        .map(|(name, confidence)| (name.to_string(), *confidence))
        .collect();
    actual.sort_by_key(|(name, confidence)| (name.clone(), *confidence as u8));
    expected.sort_by_key(|(name, confidence)| (name.clone(), *confidence as u8));
    assert_eq!(actual, expected, "calls of {caller}");
}

/// Two unrelated classes with the same members: a call must pick the receiver's own.
const ANIMALS: &str = r#"namespace Zoo;

public class Dog
{
    public Dog Friend { get; set; }
    public void Speak() { }
    public void Eat() { }
    public static Dog Create() => null;
}

public class Cat
{
    public Cat Friend { get; set; }
    public void Speak() { }
    public void Eat() { }
    public static Cat Create() => null;
}
"#;

#[test]
fn defines_members_with_code_and_bodiless_methods() {
    let source = r#"using System;
using System.Threading.Tasks;

namespace Shop
{
    public class Order
    {
        private int[] _lines = { 1, 2 };
        public event Action Closed;
        public int Id { get; set; } = 1;
        public int Total => 2;
        public int Count
        {
            get { return 3; }
        }
        public event Action Opened
        {
            add { Closed += value; }
            remove { Closed -= value; }
        }

        static Order() { }
        public Order(int id) { Id = id; }
        ~Order() { }
        public int this[int i] => _lines[i];
        public static Order operator +(Order a, Order b) => a;
        public static implicit operator int(Order o) => o.Id;

        [Obsolete("use SaveAll")]
        [CLSCompliant(false)]
        public async Task<int> Save(Order o)
        {
            int Twice(int x) => x * 2;
            await Task.Yield();
            return Twice(o.Id);
        }

        public class Line
        {
            public void Print() { }
        }
    }

    public interface IStore
    {
        void Put(Order o);
    }

    public abstract class Store
    {
        public abstract void Flush();
    }

    public class Cart(int size)
    {
        public int Size() => size;
    }
}
"#;
    let (_dir, graph) = scan(&[("Order.cs", source)]);
    let node = |name| find_node(&graph, "Order.cs", name);
    let line_of = |text| 1 + source.lines().position(|l| l.contains(text)).expect(text);

    assert_eq!(graph.files[0].language.as_str(), "csharp");
    // Fields, field-like events and auto-properties hold no code, so they are not nodes.
    let mut names: Vec<&str> = (graph.nodes.iter())
        .filter(|n| !n.external && n.name != "<module>")
        .map(|n| n.name.as_str())
        .collect();
    names.sort_unstable();
    let mut expected = [
        "Total",
        "Count",
        "Opened",
        "static Order",
        "Order",
        "~Order",
        "this[]",
        "operator +",
        "operator int",
        "Save",
        "Twice",
        "Print",
        "Put",
        "Flush",
        "Cart",
        "Size",
    ];
    expected.sort_unstable();
    assert_eq!(names, expected);

    for (name, qualified_name) in [
        ("Order", "Order.Order"),
        ("Save", "Order.Save"),
        ("Twice", "Order.Save.Twice"),
        ("Print", "Order.Line.Print"),
        ("Put", "IStore.Put"),
        ("Flush", "Store.Flush"),
        ("Cart", "Cart.Cart"),
    ] {
        assert_eq!(node(name).qualified_name, qualified_name);
    }
    for name in ["Order", "~Order", "operator +", "this[]", "Save", "Put"] {
        assert_eq!(node(name).kind, SymbolKind::Method, "{name}");
    }
    assert_eq!(node("Twice").kind, SymbolKind::Function);

    // The position is the name's: attributes and modifiers do not move it.
    let save = node("Save");
    assert_eq!(save.signature, "public async Task<int> Save(Order o)");
    assert_eq!(save.line, line_of("Task<int> Save"));
    assert_eq!(save.col, 9 + "public async Task<int> ".len());
    assert_eq!(node("Size").signature, "public int Size()");
    // A primary constructor covers its whole type.
    let cart = node("Cart");
    assert_eq!(cart.line, line_of("class Cart"));
    assert_eq!(cart.end_line, line_of("int Size()") + 1);
}

#[test]
fn static_main_is_the_main_entry_point_and_an_instance_main_is_not() {
    let (_dir, graph) = scan(&[
        (
            "a_lib/Menu.cs",
            "namespace Lib;\npublic class Menu { public void Main() { } }\n",
        ),
        (
            "z_app/Program.cs",
            "using System.Threading.Tasks;\nnamespace App;\ninternal class Program\n{\n    private static async Task Main(string[] args) { await Task.Yield(); }\n}\n",
        ),
    ]);
    // The instance `Main` is merely uncalled, so it sorts by path, after the real one.
    let main = find_node(&graph, "z_app/Program.cs", "Program.Main");
    assert_eq!(graph.entry_points.first(), Some(&main.id));
    assert!(main.is_entry_point);
}

#[test]
fn top_level_statements_are_the_main_entry_point_and_call_as_the_module() {
    let (_dir, graph) = scan(&[
        (
            "a_lib/Server.cs",
            "using System.Threading.Tasks;\nnamespace Lib;\npublic class Server\n{\n    public Server(string[] args) { }\n    public void Start() { }\n    public Task StopAsync() => null;\n    public void Uncalled() { }\n}\n",
        ),
        (
            "z_app/Program.cs",
            r#"using System;
using Lib;

var server = new Server(args);
server.Start();
Report("up");
await server.StopAsync();

static void Report(string text) { Console.WriteLine(text); }
"#,
        ),
    ]);
    let module = find_node(&graph, "z_app/Program.cs", "<module>");
    assert_eq!(graph.entry_points.first(), Some(&module.id));
    let report = find_node(&graph, "z_app/Program.cs", "Report");
    assert_eq!(report.kind, SymbolKind::Function);
    let report = label(&graph, report);
    assert_calls(
        &graph,
        "z_app/Program.cs::<module>",
        &[
            ("a_lib/Server.cs::Server.Server", Exact),
            ("a_lib/Server.cs::Server.Start", Exact),
            (&report, Exact),
            ("a_lib/Server.cs::Server.StopAsync", Exact),
        ],
    );
    assert_calls(&graph, &report, &[("ext::Console.WriteLine", External)]);
}

#[test]
fn expression_bodies_and_accessors_own_their_calls() {
    let (_dir, graph) = scan(&[(
        "Cart.cs",
        r#"using System;

public class Cart
{
    public int Total => Sum();
    public int Size
    {
        get { return Sum(); }
        set => Check(value);
    }
    public int this[int i] => Pick(i);
    public event Action Changed
    {
        add { Check(1); }
        remove { Pick(1); }
    }
    public Cart() => Check(0);
    public int Read() => Total + Size;

    private int Sum() => 1;
    private int Pick(int i) => i;
    private void Check(int i) { }
}
"#,
    )]);
    let (sum, pick, check) = (
        "Cart.cs::Cart.Sum",
        "Cart.cs::Cart.Pick",
        "Cart.cs::Cart.Check",
    );
    assert_calls(&graph, "Cart.cs::Cart.Total", &[(sum, Exact)]);
    assert_calls(
        &graph,
        "Cart.cs::Cart.Size",
        &[(sum, Exact), (check, Exact)],
    );
    assert_calls(&graph, "Cart.cs::Cart.this[]", &[(pick, Exact)]);
    assert_calls(
        &graph,
        "Cart.cs::Cart.Changed",
        &[(check, Exact), (pick, Exact)],
    );
    assert_calls(&graph, "Cart.cs::Cart.Cart", &[(check, Exact)]);
    // Reading a property is not a call.
    assert_calls(&graph, "Cart.cs::Cart.Read", &[]);
}

#[test]
fn initializers_belong_to_the_primary_constructor_or_the_module() {
    let clock = "public class Clock\n{\n    public static Clock Create() => null;\n    public static int Ticks() => 1;\n}\n";
    let (_dir, graph) = scan(&[
        ("Clock.cs", clock),
        (
            "Timer.cs",
            "public class Timer(string name)\n{\n    private Clock _clock = Clock.Create();\n    public int Start { get; } = Clock.Ticks();\n    public string Name() => name;\n}\n",
        ),
        (
            "Watch.cs",
            "public class Watch\n{\n    private Clock _clock = Clock.Create();\n    public int Start { get; } = Clock.Ticks();\n    public Watch() { }\n}\n",
        ),
    ]);
    let calls = [
        ("Clock.cs::Clock.Create", Exact),
        ("Clock.cs::Clock.Ticks", Exact),
    ];
    assert_calls(&graph, "Timer.cs::Timer.Timer", &calls);
    assert_calls(&graph, "Watch.cs::<module>", &calls);
    assert_calls(&graph, "Watch.cs::Watch.Watch", &[]);
}

#[test]
fn lambda_calls_belong_to_the_enclosing_member_and_names_are_not_calls() {
    let (_dir, graph) = scan(&[(
        "Job.cs",
        r#"using System;
using System.Collections.Generic;

public class Job
{
    public void Run(List<int> xs)
    {
        xs.ForEach(x => Step(x));
        Action<int> later = delegate (int x) { Step(x); };
        xs.ForEach(Handle);
        string name = nameof(Handle);
        Inner();
        void Inner() { Handle(1); }
    }

    private void Step(int x) { }
    private void Handle(int x) { }
}
"#,
    )]);
    assert_calls(
        &graph,
        "Job.cs::Job.Run",
        &[
            ("ext::.ForEach", External),
            ("Job.cs::Job.Step", Exact),
            ("Job.cs::Job.Step", Exact),
            ("ext::.ForEach", External),
            ("Job.cs::Job.Run.Inner", Exact),
        ],
    );
    // Local functions are nodes, so they own their calls.
    assert_calls(
        &graph,
        "Job.cs::Job.Run.Inner",
        &[("Job.cs::Job.Handle", Exact)],
    );
}

#[test]
fn a_type_name_means_the_nearest_type_in_scope() {
    let (_dir, graph) = scan(&[
        (
            "Billing.cs",
            "namespace App.Billing;\npublic class Invoice { public static void Send() { } }\n",
        ),
        (
            "Shipping.cs",
            "namespace App.Shipping;\npublic class Invoice { public static void Send() { } }\n",
        ),
        (
            "Using.cs",
            "using App.Billing;\nnamespace Client;\npublic class A { public void Run() { Invoice.Send(); } }\n",
        ),
        // Enclosing namespaces come before the file's `using` directives.
        (
            "Enclosing.cs",
            "using App.Billing;\nnamespace App.Shipping.Jobs;\npublic class B { public void Run() { Invoice.Send(); } }\n",
        ),
        (
            "Blocks.cs",
            "using App.Billing;\nnamespace App\n{\n    namespace Shipping\n    {\n        public class C { public void Run() { Invoice.Send(); } }\n    }\n}\n",
        ),
        // A nested type comes before both.
        (
            "Nested.cs",
            "using App.Billing;\nnamespace App.Shipping;\npublic class D\n{\n    public void Run() { Invoice.Send(); }\n    private class Invoice { public static void Send() { } }\n}\n",
        ),
        (
            "Qualified.cs",
            "namespace App.Reports;\npublic class E\n{\n    public void Full() { App.Billing.Invoice.Send(); }\n    public void Partial() { Shipping.Invoice.Send(); }\n    public void Global() { global::App.Billing.Invoice.Send(); }\n}\n",
        ),
    ]);
    let (billing, shipping) = ("Billing.cs::Invoice.Send", "Shipping.cs::Invoice.Send");
    for (caller, callee) in [
        ("Using.cs::A.Run", billing),
        ("Enclosing.cs::B.Run", shipping),
        ("Blocks.cs::C.Run", shipping),
        ("Nested.cs::D.Run", "Nested.cs::D.Invoice.Send"),
        ("Qualified.cs::E.Full", billing),
        ("Qualified.cs::E.Partial", shipping),
        ("Qualified.cs::E.Global", billing),
    ] {
        assert_calls(&graph, caller, &[(callee, Exact)]);
    }
}

#[test]
fn aliases_global_usings_and_using_static_bring_names_into_scope() {
    let (_dir, graph) = scan(&[
        (
            "Billing.cs",
            "namespace App.Billing;\npublic class Invoice { public static void Send() { } }\n",
        ),
        (
            "Shipping.cs",
            "namespace App.Shipping;\npublic class Invoice { public static void Send() { } }\n",
        ),
        (
            "Tools.cs",
            "namespace App.Tools;\npublic static class Scale { public static int Clamp(int x) => x; }\n",
        ),
        ("Other.cs", "namespace App.Other;\npublic static class Scale { public static int Clamp(int x) => x; }\n"),
        ("GlobalUsings.cs", "global using App.Tools;\n"),
        (
            "Alias.cs",
            "using Bill = App.Billing.Invoice;\nusing Ship = App.Shipping;\nnamespace Client;\npublic class A\n{\n    public void Type() { Bill.Send(); }\n    public void Namespace() { Ship.Invoice.Send(); }\n}\n",
        ),
        (
            "Global.cs",
            "namespace Client;\npublic class B { public void Run() { Scale.Clamp(1); } }\n",
        ),
        (
            "Static.cs",
            "using static App.Other.Scale;\nnamespace Client;\npublic class C { public void Run() { Clamp(1); } }\n\
             public class D\n{\n    public void Run() { Clamp(1); }\n    private int Clamp(int x) => x;\n}\n",
        ),
    ]);
    for (caller, callee) in [
        ("Alias.cs::A.Type", "Billing.cs::Invoice.Send"),
        ("Alias.cs::A.Namespace", "Shipping.cs::Invoice.Send"),
        ("Global.cs::B.Run", "Tools.cs::Scale.Clamp"),
        ("Static.cs::C.Run", "Other.cs::Scale.Clamp"),
        // The type's own member comes before `using static`.
        ("Static.cs::D.Run", "Static.cs::D.Clamp"),
    ] {
        assert_calls(&graph, caller, &[(callee, Exact)]);
    }
}

#[test]
fn unqualified_calls_search_local_functions_then_members_bases_and_outer_types() {
    let (_dir, graph) = scan(&[
        (
            "Component.cs",
            "namespace Lib;\npublic class Component { protected void Render() { } }\n",
        ),
        (
            "Page.cs",
            r#"using System.IO;
using Lib;
namespace Site;

public class Page : Component
{
    public void Local()
    {
        Step();
        void Step() { }
    }
    public void Member() { Step(); }
    public void Inherited() { Render(); }
    private void Step() { }
    private static void Layout() { }

    public class Row
    {
        public void Outer() { Layout(); }
    }
}

public class Widget
{
    public void Step() { }
    public void Render() { }
    public void Layout() { }
    public void Close() { }
}

public class Log : MemoryStream
{
    public void Framework() { Close(); }
}
"#,
        ),
    ]);
    for (caller, callee) in [
        ("Page.cs::Page.Local", "Page.cs::Page.Local.Step"),
        ("Page.cs::Page.Member", "Page.cs::Page.Step"),
        ("Page.cs::Page.Inherited", "Component.cs::Component.Render"),
        ("Page.cs::Page.Row.Outer", "Page.cs::Page.Layout"),
    ] {
        assert_calls(&graph, caller, &[(callee, Exact)]);
    }
    // Inherited from the framework: `Widget.Close` is unrelated.
    assert_calls(&graph, "Page.cs::Log.Framework", &[("ext::*", External)]);
}

#[test]
fn receiver_types_are_read_from_every_kind_of_declaration() {
    let (_dir, graph) = scan(&[
        ("Animals.cs", ANIMALS),
        (
            "Kennel.cs",
            r#"using System;
using System.Collections.Generic;
namespace Zoo;

public class Kennel
{
    private Dog _dog;
    public Dog Best { get; set; }
    public Kennel Next { get; set; }
    public Dog Fetch() => _dog;
    public static Dog Adopt() => null;
    public bool TryFetch(out Dog dog) { dog = _dog; return true; }

    public void Parameter(Dog x) { x.Speak(); }
    public void TypedLocal() { Dog x = Best; x.Speak(); }
    public void Pattern(object o) { if (o is Dog x) x.Speak(); }
    public void Loop(List<Dog> dogs) { foreach (Dog x in dogs) x.Speak(); }
    public void Field() { _dog.Speak(); }
    public void ThisField() { this._dog.Speak(); }
    public void Property() { Best.Speak(); }
    public void MemberChain() { Next.Next.Best.Friend.Speak(); }
    public void Cast(object o) { ((Dog)o).Speak(); }
    public void As(object o) { (o as Dog).Speak(); }

    public void NewLocal() { var x = new Dog(); x.Speak(); }
    public void TargetTypedNew() { Dog x = new(); x.Speak(); }
    public void CallLocal() { var x = Fetch(); x.Speak(); }
    public void OutVariable() { if (TryFetch(out Dog x)) x.Speak(); }
    public void CallResult() { Next.Fetch().Speak(); }
    public void StaticCallResult() { Kennel.Adopt().Speak(); }
}

public class BiteError : Exception { public void Speak() { } }

public class Vet
{
    public void Catch() { try { } catch (BiteError x) { x.Speak(); } }
}
"#,
        ),
    ]);
    let speak = ("Animals.cs::Dog.Speak", Exact);
    for caller in [
        "Parameter",
        "TypedLocal",
        "Pattern",
        "Loop",
        "Field",
        "ThisField",
        "Property",
        "MemberChain",
        "Cast",
        "As",
    ] {
        assert_calls(&graph, &format!("Kennel.cs::Kennel.{caller}"), &[speak]);
    }
    for (caller, first) in [
        // `Dog` has no written constructor.
        ("NewLocal", ("ext::*", External)),
        ("TargetTypedNew", ("ext::*", External)),
        ("CallLocal", ("Kennel.cs::Kennel.Fetch", Exact)),
        ("OutVariable", ("Kennel.cs::Kennel.TryFetch", Exact)),
        ("CallResult", ("Kennel.cs::Kennel.Fetch", Exact)),
        ("StaticCallResult", ("Kennel.cs::Kennel.Adopt", Exact)),
    ] {
        assert_calls(
            &graph,
            &format!("Kennel.cs::Kennel.{caller}"),
            &[first, speak],
        );
    }
    assert_calls(
        &graph,
        "Kennel.cs::Vet.Catch",
        &[("Kennel.cs::BiteError.Speak", Exact)],
    );
}

#[test]
fn a_variable_has_the_type_of_its_own_scope() {
    let (_dir, graph) = scan(&[
        ("Animals.cs", ANIMALS),
        (
            "Walk.cs",
            r#"using System.Collections.Generic;
namespace Zoo;

public class Walk
{
    private Cat pet;

    public void Branches(bool big, Dog dog, Cat cat)
    {
        if (big) { Dog pet = dog; pet.Speak(); }
        else { Cat pet = cat; pet.Eat(); }
    }

    public void Loops(List<Dog> dogs, List<Cat> cats)
    {
        foreach (Dog x in dogs) { x.Speak(); }
        foreach (Cat x in cats) { x.Eat(); }
    }

    public void Shadowed(Dog pet) { pet.Speak(); this.pet.Eat(); }
    public void Field() { pet.Speak(); }
}
"#,
        ),
    ]);
    let both = [
        ("Animals.cs::Dog.Speak", Exact),
        ("Animals.cs::Cat.Eat", Exact),
    ];
    for caller in ["Branches", "Loops", "Shadowed"] {
        assert_calls(&graph, &format!("Walk.cs::Walk.{caller}"), &both);
    }
    assert_calls(
        &graph,
        "Walk.cs::Walk.Field",
        &[("Animals.cs::Cat.Speak", Exact)],
    );
}

#[test]
fn a_member_named_like_a_type_is_the_receiver_and_still_reaches_statics() {
    let (_dir, graph) = scan(&[
        ("Animals.cs", ANIMALS),
        (
            "Owner.cs",
            r#"namespace Zoo;

public class Owner
{
    public Dog Dog { get; set; }
    public void Instance() { Dog.Speak(); }
    public void Static() { Dog.Create(); }
}

public class Swapped
{
    public Dog Cat { get; set; }
    public void Run() { Cat.Speak(); }
}

public class Plain
{
    public void Run() { Cat.Create(); }
}
"#,
        ),
    ]);
    for (caller, callee) in [
        ("Owner.Instance", "Animals.cs::Dog.Speak"),
        ("Owner.Static", "Animals.cs::Dog.Create"),
        ("Swapped.Run", "Animals.cs::Dog.Speak"),
        ("Plain.Run", "Animals.cs::Cat.Create"),
    ] {
        assert_calls(&graph, &format!("Owner.cs::{caller}"), &[(callee, Exact)]);
    }
}

#[test]
fn awaited_nullable_and_null_conditional_receivers_keep_their_type() {
    let (_dir, graph) = scan(&[
        ("Animals.cs", ANIMALS),
        (
            "Loader.cs",
            r#"using System.Threading.Tasks;
namespace Zoo;

public class Loader
{
    public Dog? Best { get; set; }
    public Dog? Find() => Best;
    public Task<Dog> LoadAsync() => null;
    public ValueTask<Dog> PeekAsync() => default;

    public void Nullable(Dog? x) { x?.Speak(); }
    public void Members(Loader? x) { x?.Best?.Friend.Speak(); }
    public void Chain(Loader? x) { x?.Find()?.Speak(); }
    public void Forgiven(Loader? x) { x!.Find()!.Speak(); }
    public async Task Awaited() { (await LoadAsync()).Speak(); }
    public async Task AwaitedLocal(Loader x) { var dog = await x.PeekAsync(); dog.Speak(); }
}

public class Shelter
{
    public Cat Find() => null;
    public Task<Cat> LoadAsync() => null;
}
"#,
        ),
    ]);
    let speak = ("Animals.cs::Dog.Speak", Exact);
    assert_calls(&graph, "Loader.cs::Loader.Nullable", &[speak]);
    assert_calls(&graph, "Loader.cs::Loader.Members", &[speak]);
    for (caller, first) in [
        ("Chain", "Loader.cs::Loader.Find"),
        ("Forgiven", "Loader.cs::Loader.Find"),
        ("Awaited", "Loader.cs::Loader.LoadAsync"),
        ("AwaitedLocal", "Loader.cs::Loader.PeekAsync"),
    ] {
        assert_calls(
            &graph,
            &format!("Loader.cs::Loader.{caller}"),
            &[(first, Exact), speak],
        );
    }
}

#[test]
fn overloads_are_narrowed_by_argument_count() {
    let (_dir, graph) = scan(&[(
        "Store.cs",
        r#"public class Store
{
    public void Save() { }
    public void Save(int id) { }
    public void Save(string name) { }
    public void Save(int id, string name) { }
    public void Open() { }
    public void Open(string path, bool create = false, int retries = 1) { }
    public void Log() { }
    public void Log(string format, params object[] args) { }
    public int Max(int a, int b) => a;

    public void None() { Save(); }
    public void Two() { Save(Max(1, 2), "a,b"); }
    public void Ambiguous(dynamic x) { Save(x); }
    public void Optional() { Open(); Open("a"); Open("a", true, 2); }
    public void Params() { Log(); Log("a"); Log("a", 1, 2, 3); }
}
"#,
    )]);
    assert_calls(
        &graph,
        "Store.cs::Store.None",
        &[("Store.cs::Store.Save()", Exact)],
    );
    assert_calls(
        &graph,
        "Store.cs::Store.Two",
        &[
            ("Store.cs::Store.Save(int id, string name)", Exact),
            ("Store.cs::Store.Max", Exact),
        ],
    );
    assert_calls(
        &graph,
        "Store.cs::Store.Ambiguous",
        &[
            ("Store.cs::Store.Save(int id)", Heuristic),
            ("Store.cs::Store.Save(string name)", Heuristic),
        ],
    );
    let open = "Store.cs::Store.Open(string path, bool create = false, int retries = 1)";
    assert_calls(
        &graph,
        "Store.cs::Store.Optional",
        &[
            ("Store.cs::Store.Open()", Exact),
            (open, Exact),
            (open, Exact),
        ],
    );
    let log = "Store.cs::Store.Log(string format, params object[] args)";
    assert_calls(
        &graph,
        "Store.cs::Store.Params",
        &[("Store.cs::Store.Log()", Exact), (log, Exact), (log, Exact)],
    );
}

#[test]
fn constructor_calls_reach_the_written_constructor() {
    let (_dir, graph) = scan(&[
        (
            "Order.cs",
            r#"using System;
namespace Shop;

public class Entity
{
    public Entity() : this(0) { }
    public Entity(int id) { }
}

public class Order : Entity
{
    public string Name { get; set; }
    public Order() : base(1) { }
    public Order(string name) : this() { }
    public void Ship() { }
}

public class Line(Order order) : Entity(5)
{
    public void Print() { order.Ship(); }
}

public record Point(int X, int Y);

public class Plain { }

public class OrderError : Exception
{
    public OrderError(string text) : base(text) { }
}
"#,
        ),
        (
            "Old.cs",
            "namespace Old;\npublic class Order\n{\n    public Order(string name) { }\n    public void Ship() { }\n}\npublic class Plain { public Plain() { } }\n",
        ),
        (
            "Factory.cs",
            r#"namespace Shop;

public class Factory
{
    public void Named() { var x = new Order("a"); }
    public void TargetTyped() { Order x = new("a"); }
    public void Initializer() { var x = new Order { Name = "a" }; }
    public void Primary(Order order) { var x = new Line(order); }
    public void Record() { var x = new Point(1, 2); }
    public void Unwritten() { var x = new Plain(); }
}
"#,
        ),
    ]);
    for (caller, callee) in [
        (
            "Order.cs::Entity.Entity()",
            "Order.cs::Entity.Entity(int id)",
        ),
        ("Order.cs::Order.Order()", "Order.cs::Entity.Entity(int id)"),
        (
            "Order.cs::Order.Order(string name)",
            "Order.cs::Order.Order()",
        ),
        ("Order.cs::Line.Line", "Order.cs::Entity.Entity(int id)"),
        ("Order.cs::Line.Print", "Order.cs::Order.Ship"),
        (
            "Factory.cs::Factory.Named",
            "Order.cs::Order.Order(string name)",
        ),
        (
            "Factory.cs::Factory.TargetTyped",
            "Order.cs::Order.Order(string name)",
        ),
        ("Factory.cs::Factory.Initializer", "Order.cs::Order.Order()"),
        ("Factory.cs::Factory.Primary", "Order.cs::Line.Line"),
        ("Factory.cs::Factory.Record", "Order.cs::Point.Point"),
    ] {
        assert_calls(&graph, caller, &[(callee, Exact)]);
    }
    assert_calls(
        &graph,
        "Factory.cs::Factory.Unwritten",
        &[("ext::*", External)],
    );
    assert_calls(
        &graph,
        "Order.cs::OrderError.OrderError",
        &[("ext::*", External)],
    );
}

#[test]
fn partial_types_and_inherited_members_are_found_in_other_files() {
    let (_dir, graph) = scan(&[
        // `Storage.Base` is in scope here, but the base is written in the other part, where
        // `Base` means `Legacy.Base`.
        (
            "Repo.cs",
            "using Storage;\nnamespace App;\npublic partial class Repo\n{\n    public void Part() { Load(); }\n    public void Inherited() { Find(1); }\n}\n",
        ),
        (
            "Repo.Load.cs",
            r#"using Legacy;
namespace App;

public partial class Repo : Base
{
    private void Load() { }
    public override void Save() { base.Save(); }
    public void Own() { this.Save(); }
}
"#,
        ),
        (
            "Legacy.cs",
            "namespace Legacy;\npublic class Base : Root { public virtual void Save() { } }\n",
        ),
        ("Root.cs", "namespace Legacy;\npublic class Root { public void Find(int id) { } }\n"),
        (
            "Storage.cs",
            "namespace Storage;\npublic class Base\n{\n    public virtual void Save() { }\n    public void Find(int id) { }\n}\n",
        ),
        // Another namespace's `Repo` is another type.
        (
            "Other.cs",
            "namespace Other;\npublic partial class Repo\n{\n    private void Load() { }\n    public void Find(int id) { }\n}\n",
        ),
        (
            "Client.cs",
            "namespace App;\npublic class Client\n{\n    public void Receiver(Repo repo) { repo.Find(1); }\n    public void Virtual(Legacy.Base x) { x.Save(); }\n}\n",
        ),
    ]);
    for (caller, callee) in [
        ("Repo.cs::Repo.Part", "Repo.Load.cs::Repo.Load"),
        ("Repo.cs::Repo.Inherited", "Root.cs::Root.Find"),
        ("Repo.Load.cs::Repo.Save", "Legacy.cs::Base.Save"),
        ("Repo.Load.cs::Repo.Own", "Repo.Load.cs::Repo.Save"),
        ("Client.cs::Client.Receiver", "Root.cs::Root.Find"),
        // A virtual method with a body is a certain target: its overrides are not guessed.
        ("Client.cs::Client.Virtual", "Legacy.cs::Base.Save"),
    ] {
        assert_calls(&graph, caller, &[(callee, Exact)]);
    }
}

#[test]
fn calls_on_an_interface_also_reach_its_implementations() {
    let (_dir, graph) = scan(&[
        (
            "Stores.cs",
            r#"namespace App;

public interface IStore { void Save(int id); }
public interface IFileStore : IStore { }

public class SqlStore : IStore
{
    public void Save(int id) { }
}

public class FileStore : IFileStore
{
    public void Save(int id) { }
    public void Save(int id, bool flush) { }
}

public class Unrelated
{
    public void Save(int id) { }
}

public class Client
{
    public void Interface(IStore store) { store.Save(1); }
    public void Concrete(SqlStore store) { store.Save(1); }
}
"#,
        ),
        (
            "Other.cs",
            "namespace Other;\npublic interface IStore { void Save(int id); }\npublic class MemoryStore : IStore { public void Save(int id) { } }\n",
        ),
        (
            "Shapes.cs",
            r#"namespace App;

public abstract class Shape
{
    public abstract int Area();
    public int Twice() => Area() * 2;
}

public class Square : Shape { public override int Area() => 4; }
public class Tile : Square { public override int Area() => 5; }
public class Room { public int Area() => 6; }
"#,
        ),
    ]);
    assert_calls(
        &graph,
        "Stores.cs::Client.Interface",
        &[
            ("Stores.cs::IStore.Save", Exact),
            ("Stores.cs::SqlStore.Save", Heuristic),
            ("Stores.cs::FileStore.Save(int id)", Heuristic),
        ],
    );
    assert_calls(
        &graph,
        "Stores.cs::Client.Concrete",
        &[("Stores.cs::SqlStore.Save", Exact)],
    );
    assert_calls(
        &graph,
        "Shapes.cs::Shape.Twice",
        &[
            ("Shapes.cs::Shape.Area", Exact),
            ("Shapes.cs::Square.Area", Heuristic),
            ("Shapes.cs::Tile.Area", Heuristic),
        ],
    );
}

#[test]
fn guesses_stop_at_eight_candidates() {
    for count in [8, 9] {
        let mut source = String::from(
            "public interface IJob { void Run(); }\n\
             public class Client\n{\n    public void Interface(IJob job) { job.Run(); }\n    public void Unknown(dynamic x) { x.Handle(); }\n}\n",
        );
        for i in 0..count {
            source += &format!(
                "public class Job{i} : IJob\n{{\n    public void Run() {{ }}\n    public void Handle() {{ }}\n}}\n"
            );
        }
        let (_dir, graph) = scan(&[("Jobs.cs", &source)]);
        let guesses = |method: &str| -> Vec<String> {
            let kept = if count <= 8 { count } else { 0 };
            (0..kept)
                .map(|i| format!("Jobs.cs::Job{i}.{method}"))
                .collect()
        };
        let (runs, handles) = (guesses("Run"), guesses("Handle"));
        let mut interface = vec![("Jobs.cs::IJob.Run", Exact)];
        interface.extend(runs.iter().map(|name| (name.as_str(), Heuristic)));
        assert_calls(&graph, "Jobs.cs::Client.Interface", &interface);
        let mut unknown: Vec<_> = (handles.iter())
            .map(|name| (name.as_str(), Heuristic))
            .collect();
        if unknown.is_empty() {
            unknown.push(("ext::.Handle", External));
        }
        assert_calls(&graph, "Jobs.cs::Client.Unknown", &unknown);
    }
}

#[test]
fn extension_methods_need_their_namespace_in_scope_and_yield_to_members() {
    let (_dir, graph) = scan(&[
        (
            "Text.cs",
            r#"using System.Collections.Generic;
namespace App.Text;

public class Animal { }
public class Dog : Animal { public void Sit() { } }

public static class Extensions
{
    public static string Slug(this string text) => text;
    public static string Slug(this string text, int max) => text;
    public static int Total(this IEnumerable<int> xs) => 0;
    public static void Greet(this Animal animal) { }
    public static void Sit(this Dog dog) { }
}
"#,
        ),
        (
            "Fast.cs",
            r#"using System.Collections.Generic;
namespace App.Fast;

public static class Extensions
{
    public static string Slug(this string text) => text;
    public static void Reverse(this List<int> xs) { }
}
"#,
        ),
        (
            "Client.cs",
            r#"using System.Collections.Generic;
using App.Text;
namespace Client;

public class Post
{
    public void Same(string title) { title.Slug(); }
    public void Counted(string title) { title.Slug(5); }
    public void Base(Dog dog) { dog.Greet(); }
    public void Member(Dog dog) { dog.Sit(); }
    public void Converted(List<int> xs) { xs.Total(); }
    public void OutOfScope(List<int> xs) { xs.Reverse(); }
    public void Static(string title) { Extensions.Slug(title, 5); }
}
"#,
        ),
        (
            "Quick.cs",
            "using App.Fast;\nnamespace Client;\npublic class Quick { public void Run(string title) { title.Slug(); } }\n",
        ),
    ]);
    let counted = "Text.cs::Extensions.Slug(this string text, int max)";
    for (caller, callee, confidence) in [
        (
            "Client.cs::Post.Same",
            "Text.cs::Extensions.Slug(this string text)",
            Exact,
        ),
        ("Client.cs::Post.Counted", counted, Exact),
        ("Client.cs::Post.Base", "Text.cs::Extensions.Greet", Exact),
        ("Client.cs::Post.Member", "Text.cs::Dog.Sit", Exact),
        (
            "Client.cs::Post.Converted",
            "Text.cs::Extensions.Total",
            Heuristic,
        ),
        ("Client.cs::Post.OutOfScope", "ext::.Reverse", External),
        ("Client.cs::Post.Static", counted, Exact),
        ("Quick.cs::Quick.Run", "Fast.cs::Extensions.Slug", Exact),
    ] {
        assert_calls(&graph, caller, &[(callee, confidence)]);
    }
}

#[test]
fn framework_receivers_are_external_even_when_the_project_has_the_method() {
    let (_dir, graph) = scan(&[
        (
            "Basket.cs",
            r#"using System;
using System.Collections.Generic;
namespace Shop;

public class Basket
{
    private readonly Dictionary<string, Basket> _parts;
    public void Add(int item) { }
    public void Add(string name, Basket part) { }

    public void Parameter(List<int> xs) { xs.Add(1); }
    public void Conditional(List<int>? xs) { xs?.Add(1); }
    public void Field(Basket part) { _parts.Add("a", part); }
    public void Static() { Console.WriteLine("a"); }
    public void Own(Basket part) { part.Add(1); }
}
"#,
        ),
        // Not in scope in `Shop`.
        (
            "Fakes.cs",
            "namespace Fakes;\npublic static class Console { public static void WriteLine(string text) { } }\n",
        ),
    ]);
    for caller in ["Parameter", "Conditional", "Field"] {
        let caller = format!("Basket.cs::Basket.{caller}");
        assert_calls(&graph, &caller, &[("ext::.Add", External)]);
    }
    assert_calls(
        &graph,
        "Basket.cs::Basket.Static",
        &[("ext::Console.WriteLine", External)],
    );
    assert_calls(
        &graph,
        "Basket.cs::Basket.Own",
        &[("Basket.cs::Basket.Add(int item)", Exact)],
    );
}

#[test]
fn unknown_receivers_are_guessed_by_name_except_object_methods() {
    let (_dir, graph) = scan(&[
        ("Animals.cs", ANIMALS),
        (
            "Guess.cs",
            r#"using System;
using System.Collections.Generic;
namespace Zoo;

public class Robot
{
    public override string ToString() => "robot";
    public override int GetHashCode() => 1;
}

public class Guess
{
    public void Dynamic(dynamic x) { x.Speak(); }
    public void Untyped() { Run(x => x.Speak()); }
    public void Several() { Run((ref a, b) => b.Speak()); }
    public void Typed(List<Dog> dogs) { dogs.ForEach((Dog x) => x.Speak()); }
    public void ObjectMethods(dynamic x) { x.ToString(); x.GetHashCode(); }
    public void TypeParameter<T>(T x) { x.ToString(); }
}
"#,
        ),
        ("Broken.cs", "x => x()"),
    ]);
    let dog = "Animals.cs::Dog.Speak";
    let guesses = [(dog, Heuristic), ("Animals.cs::Cat.Speak", Heuristic)];
    let for_each = ("ext::.ForEach", External);
    assert_calls(&graph, "Guess.cs::Guess.Dynamic", &guesses);
    let run = [("ext::Run", External), guesses[0], guesses[1]];
    assert_calls(&graph, "Guess.cs::Guess.Untyped", &run);
    assert_calls(&graph, "Guess.cs::Guess.Several", &run);
    assert_calls(&graph, "Guess.cs::Guess.Typed", &[for_each, (dog, Exact)]);
    // Outside a class this is a syntax error, but `x` is still a parameter and not a method.
    assert_calls(&graph, "Broken.cs::<module>", &[("ext::.x", External)]);
    assert_calls(
        &graph,
        "Guess.cs::Guess.ObjectMethods",
        &[
            ("ext::.ToString", External),
            ("ext::.GetHashCode", External),
        ],
    );
    assert_calls(
        &graph,
        "Guess.cs::Guess.TypeParameter",
        &[("ext::.ToString", External)],
    );
}

#[test]
fn generic_types_and_methods_resolve_without_their_type_arguments() {
    let (_dir, graph) = scan(&[(
        "Box.cs",
        r#"using System.Collections.Generic;
using System.Threading.Tasks;
namespace App;

public class Box<T>
{
    public Box(T item) { }
    public T Get() => default;
    public Box<U> Map<U>(U item) => null;
}

public class Crate<T>
{
    public Crate(T item) { }
    public T Get() => default;
}

public class Repo<T>
{
    public void Save(T item) { }
    public Task<Box<T>> LoadAsync() => null;
}

public class NameRepo : Repo<string>
{
    public static R Convert<R>(object o) => default;

    public void Receiver(Box<Dictionary<string, int>> box) { box.Get(); }
    public void Construct() { var box = new Box<int>(1); box.Get(); }
    public void GenericMethod(Box<int> box) { box.Map<string>("a").Get(); }
    public void GenericBase() { Save("a"); }
    public async Task Nested() { (await LoadAsync()).Get(); }
    public void Unqualified() { Convert<int>(1); }
    public void Static() { NameRepo.Convert<int>(1); }
}
"#,
    )]);
    let get = ("Box.cs::Box.Get", Exact);
    assert_calls(&graph, "Box.cs::NameRepo.Receiver", &[get]);
    for (caller, first) in [
        ("Construct", "Box.cs::Box.Box"),
        ("GenericMethod", "Box.cs::Box.Map"),
        ("Nested", "Box.cs::Repo.LoadAsync"),
    ] {
        let caller = format!("Box.cs::NameRepo.{caller}");
        assert_calls(&graph, &caller, &[(first, Exact), get]);
    }
    for (caller, callee) in [
        ("GenericBase", "Box.cs::Repo.Save"),
        ("Unqualified", "Box.cs::NameRepo.Convert"),
        ("Static", "Box.cs::NameRepo.Convert"),
    ] {
        assert_calls(
            &graph,
            &format!("Box.cs::NameRepo.{caller}"),
            &[(callee, Exact)],
        );
    }
}

#[test]
fn overloads_are_narrowed_by_argument_types() {
    let (_dir, graph) = scan(&[(
        "Log.cs",
        r#"using System;
namespace App;

public class Animal { }
public class Dog : Animal { }
public class Text { public static implicit operator Text(string text) => new Text(); }

public class Log
{
    public void Write(object value) { }
    public void Write(string value) { }
    public void Write(int value) { }
    public void Write(int? value) { }
    public void Write(Animal value) { }

    public void Feed(Animal value) { }
    public void Feed(Text value) { }

    public void Same(object a, object b) { }
    public void Same<T>(T a, T b) { }

    public void Literals() { Write("a"); Write(1); Write(true); }
    public void Declared(int? count, object any) { Write(count); Write(any); }
    public void Derived(Dog dog) { Write(dog); Write(new Animal()); }
    public void Converted() { Feed("a"); }
    public void Mixed(object any) { Same("a", any); Same(any, any); }
    public void Unknown() { Write(Environment.TickCount); }
}
"#,
    )]);
    let write = |ty: &str| format!("Log.cs::Log.Write({ty} value)");
    let [object, string, int, nullable, animal] =
        ["object", "string", "int", "int?", "Animal"].map(write);
    assert_calls(
        &graph,
        "Log.cs::Log.Literals",
        &[(&string, Exact), (&int, Exact), (&object, Exact)],
    );
    assert_calls(
        &graph,
        "Log.cs::Log.Declared",
        &[(&nullable, Exact), (&object, Exact)],
    );
    assert_calls(
        &graph,
        "Log.cs::Log.Derived",
        &[(&animal, Exact), (&animal, Exact), ("ext::*", External)],
    );
    assert_calls(
        &graph,
        "Log.cs::Log.Converted",
        &[("Log.cs::Log.Feed(Text value)", Exact)],
    );
    let objects = "Log.cs::Log.Same(object a, object b)";
    assert_calls(
        &graph,
        "Log.cs::Log.Mixed",
        &[
            (objects, Heuristic),
            ("Log.cs::Log.Same(T a, T b)", Heuristic),
            (objects, Exact),
        ],
    );
    let guesses = [object, string, int, nullable, animal];
    let guesses = guesses.each_ref().map(|name| (name.as_str(), Heuristic));
    assert_calls(&graph, "Log.cs::Log.Unknown", &guesses);
}

#[test]
fn types_that_differ_in_type_parameters_are_different_types() {
    let (_dir, graph) = scan(&[(
        "Result.cs",
        r#"namespace App;

public class Result
{
    public void Check() { }
    public static Result<T> Of<T>(T value) => new Result<T>();
    public static Result Of(int code) => new Result();
}

public class Result<T>
{
    public void Check() { }
}

public class Use
{
    public void Plain(Result r) { r.Check(); }
    public void Generic(Result<int> r) { r.Check(); }
    public void Explicit(int x) { Result.Of<int>(x); }
}
"#,
    )]);
    let callees = |line: usize| {
        let edges = graph.edges.iter().filter(|e| e.line == line);
        let callee = |e: &Edge| graph.nodes.iter().find(|n| n.id == e.callee_id);
        let found = edges.filter_map(|e| Some((callee(e)?.line, e.confidence)));
        found.collect::<Vec<_>>()
    };
    assert_eq!(callees(17), [(5, Exact)]);
    assert_eq!(callees(18), [(12, Exact)]);
    assert_eq!(callees(19), [(6, Exact)]);
}

#[test]
fn global_usings_apply_to_their_own_directory() {
    let extension = "namespace Tools;\npublic static class Text { public static void Shout(this string text) { } }\n";
    let caller = "public class Caller { public void Call(string text) { text.Shout(); } }\n";
    let (_dir, graph) = scan(&[
        ("Tools/Text.cs", extension),
        ("App/Usings.cs", "global using Tools;\n"),
        ("App/Sub/Caller.cs", caller),
        ("AppTests/Caller.cs", caller),
    ]);
    let shout = ("Tools/Text.cs::Text.Shout", Exact);
    assert_calls(&graph, "App/Sub/Caller.cs::Caller.Call", &[shout]);
    let external = ("ext::.Shout", External);
    assert_calls(&graph, "AppTests/Caller.cs::Caller.Call", &[external]);
}

#[test]
fn explicit_interface_implementations_are_reached_through_the_interface_only() {
    let (_dir, graph) = scan(&[(
        "Job.cs",
        r#"public interface IJob { void Run(); }

public class Job : IJob
{
    void IJob.Run() { }
}

public class Use
{
    public void Interface(IJob job) { job.Run(); }
    public void Class(Job job) { job.Run(); }
}
"#,
    )]);
    assert_calls(
        &graph,
        "Job.cs::Use.Interface",
        &[("Job.cs::IJob.Run", Exact), ("Job.cs::Job.Run", Heuristic)],
    );
    assert_calls(&graph, "Job.cs::Use.Class", &[("ext::*", External)]);
}

#[test]
fn signatures_start_after_attributes_comments_and_directives() {
    let (_dir, graph) = scan(&[(
        "Sig.cs",
        r#"public class Sig
{
    [Fact]
    // why
#if NET
    [Obsolete]
#endif
    public void Run(int x) { }
}
"#,
    )]);
    let run = find_node(&graph, "Sig.cs", "Sig.Run");
    assert_eq!(run.signature, "public void Run(int x)");
}

#[test]
fn ref_and_scoped_are_not_part_of_a_type() {
    let (_dir, graph) = scan(&[(
        "Refs.cs",
        r#"public struct Slot { public void Run() { } }
public class Refs
{
    Slot[] slots;
    ref Slot At(int i) => ref slots[i];
    void Take(scoped ref Slot slot) { }
    void Take(object other) { }
    void Use(scoped Slot s)
    {
        ref var a = ref slots[0];
        a.Run(); At(1).Run(); s.Run(); Take(s);
        foreach (ref readonly var b in slots) b.Run();
    }
}
"#,
    )]);
    let run = ("Refs.cs::Slot.Run", Exact);
    let take = ("Refs.cs::Refs.Take(scoped ref Slot slot)", Exact);
    let at = ("Refs.cs::Refs.At", Exact);
    let calls = [run, run, run, run, take, at];
    assert_calls(&graph, "Refs.cs::Refs.Use", &calls);
}

#[test]
fn a_result_is_a_guess_when_overloads_return_different_types() {
    let (_dir, graph) = scan(&[(
        "Two.cs",
        r#"public class A { public void Go() { } }
public class B { public void Go() { } }
public class Two
{
    public A Get() => null;
    public B Get(int i) => null;
    void Use() { Get().Go(); }
}
"#,
    )]);
    let get = ("Two.cs::Two.Get()", Exact);
    let go = ("Two.cs::B.Go", Heuristic);
    assert_calls(&graph, "Two.cs::Two.Use", &[get, go]);
}

#[test]
fn query_variables_have_the_type_of_their_source() {
    let (_dir, graph) = scan(&[(
        "Query.cs",
        r#"using System.Collections.Generic;
public class Item { public Part Part; public bool Ok() => true; }
public class Part { public bool Fits() => true; }
public class Query
{
    void Run(List<Item> a, List<Part> b)
    {
        var q = from x in a let y = x.Part join z in b on y.Fits() equals z.Fits() where x.Ok() select x;
    }
}
"#,
    )]);
    let fits = ("Query.cs::Part.Fits", Exact);
    let ok = ("Query.cs::Item.Ok", Exact);
    assert_calls(&graph, "Query.cs::Query.Run", &[fits, fits, ok]);
}

#[test]
fn members_of_an_extension_block_extend_its_receiver() {
    let (_dir, graph) = scan(&[(
        "Ext.cs",
        r#"public class Foo { }
public static class Ext
{
    extension(Foo foo)
    {
        public void Zap(int n) { }
        public static Foo Make() => null;
    }
}
public class Use { void Run(Foo f) { f.Zap(1); Ext.Zap(f, 1); Foo.Make(); f.Zap(); } }
"#,
    )]);
    let zap = ("Ext.cs::Ext.Zap", Exact);
    let make = ("Ext.cs::Ext.Make", Exact);
    let unknown = ("ext::.Zap", External);
    assert_calls(&graph, "Ext.cs::Use.Run", &[zap, zap, make, unknown]);
}

#[test]
fn arguments_of_unknown_type_rule_no_overload_out() {
    let (_dir, graph) = scan(&[(
        "Args.cs",
        r#"using System;
public class Args : Framework
{
    void Set(string s) { }
    void Set(int n) { }
    void Set(object o) { }
    void Name(int x) { Set(nameof(x)); }
    void Default(int? x) { Set(x ?? 1); }
    void Alias(String s) { Set(s); }
    int Property { set { Set(value); } }
    void Inherited() { Set(Title); }
}
"#,
    )]);
    let [string, int, object] =
        ["string s", "int n", "object o"].map(|param| format!("Args.cs::Args.Set({param})"));
    assert_calls(&graph, "Args.cs::Args.Name", &[(&string, Exact)]);
    assert_calls(&graph, "Args.cs::Args.Default", &[(&int, Exact)]);
    assert_calls(&graph, "Args.cs::Args.Alias", &[(&string, Exact)]);
    let all = [string, int, object];
    let all = all.each_ref().map(|name| (name.as_str(), Heuristic));
    assert_calls(&graph, "Args.cs::Args.Property", &all);
    assert_calls(&graph, "Args.cs::Args.Inherited", &all);
}

#[test]
fn only_methods_are_called_by_name() {
    let (_dir, graph) = scan(&[(
        "Delete.cs",
        r#"public class Delete : Endpoint
{
    public Delete(string route) { }
    public int Count { get { return 3; } }
    void Configure(Delete other) { Delete("/x"); other.Count(); }
}
"#,
    )]);
    let external = ("ext::*", External);
    let configure = "Delete.cs::Delete.Configure";
    assert_calls(&graph, configure, &[external, external]);
}

#[test]
fn a_type_that_several_projects_have_means_the_nearest() {
    let program = "class Program { static void Run() { } static void Main() { Run(); } }";
    let files: Vec<String> = (0..12).map(|i| format!("s{i}/Program.cs")).collect();
    let files: Vec<_> = files.iter().map(|path| (path.as_str(), program)).collect();
    let (_dir, graph) = scan(&files);
    let run = ("s9/Program.cs::Program.Run", Exact);
    assert_calls(&graph, "s9/Program.cs::Program.Main", &[run]);
}

#[test]
fn types_nested_in_a_base_class_are_in_scope() {
    let (_dir, graph) = scan(&[(
        "Nested.cs",
        r#"public class Item { public void Go() { } }
public class Base { protected class Item { public Item() { } public void Go() { } } }
public class Derived : Base { void Use() { var item = new Item(); item.Go(); } }
"#,
    )]);
    let new = ("Nested.cs::Base.Item.Item", Exact);
    let go = ("Nested.cs::Base.Item.Go", Exact);
    assert_calls(&graph, "Nested.cs::Derived.Use", &[new, go]);
}

#[test]
fn a_namespace_alias_can_be_followed_by_colons() {
    let (_dir, graph) = scan(&[
        (
            "Channel.cs",
            "namespace Grpc.Core;\npublic class Channel { public void Open() { } }\n",
        ),
        (
            "Use.cs",
            "using grpc = Grpc.Core;\nclass Use { void Run(grpc::Channel c) { c.Open(); } }\n",
        ),
    ]);
    let open = ("Channel.cs::Channel.Open", Exact);
    assert_calls(&graph, "Use.cs::Use.Run", &[open]);
}

#[test]
fn a_method_that_does_not_fit_is_a_guess_and_yields_to_an_extension() {
    let (_dir, graph) = scan(&[(
        "Builder.cs",
        r#"public class Builder
{
    public void Add(string name) { }
    public void Put(string name) { }
}
public static class Extensions { public static void Add(this Builder builder, int count) { } }
public class Use { void Run(Builder b) { b.Add(5); b.Put(5); } }
"#,
    )]);
    let add = ("Builder.cs::Extensions.Add", Exact);
    let put = ("Builder.cs::Builder.Put", Heuristic);
    assert_calls(&graph, "Builder.cs::Use.Run", &[add, put]);
}

#[test]
fn a_named_argument_may_belong_to_the_longer_overload() {
    let (_dir, graph) = scan(&[(
        "Named.cs",
        r#"public class Named
{
    void Add(string name, int size) { }
    void Add(string name, int size = 0, int scale = 0) { }
    void Use() { Add("a", scale: 5); Add("a", 5); }
}
"#,
    )]);
    let short = "Named.cs::Named.Add(string name, int size)";
    let long = "Named.cs::Named.Add(string name, int size = 0, int scale = 0)";
    let calls = [(short, Heuristic), (long, Heuristic), (short, Exact)];
    assert_calls(&graph, "Named.cs::Named.Use", &calls);
}

#[test]
fn types_that_are_their_own_base_are_searched_once() {
    let (_dir, graph) = scan(&[(
        "Cycle.cs",
        r#"public class A : B { public void Go() { } }
public class B : A { void Use() { Go(); Missing(); } }
"#,
    )]);
    let calls = [("Cycle.cs::A.Go", Exact), ("ext::Missing", External)];
    assert_calls(&graph, "Cycle.cs::B.Use", &calls);
}

#[test]
fn extension_overloads_are_compared_by_receiver_and_arguments() {
    let (_dir, graph) = scan(&[(
        "Ext.cs",
        r#"public class Base { }
public class S : Base { }
public static class E
{
    public static void Add(this Base b, int n) { }
    public static void Add(this S s, int n, int c = 0) { }
    public static void F(this S s, int a) { }
    public static void F(this S s, string b, int c = 0) { }
}
public class U { void M(S s) { s.F(Lib.Name); s.F("a"); s.Add(1); } }
"#,
    )]);
    let int = "Ext.cs::E.F(this S s, int a)";
    let string = "Ext.cs::E.F(this S s, string b, int c = 0)";
    let add = "Ext.cs::E.Add(this S s, int n, int c = 0)";
    let calls = [
        (int, Heuristic),
        (string, Heuristic),
        (string, Exact),
        (add, Exact),
    ];
    assert_calls(&graph, "Ext.cs::U.M", &calls);
}

#[test]
fn members_come_from_the_nearest_type_of_that_name() {
    let context = |ty: &str| {
        format!("public class {ty} {{ public void Run() {{ }} }} public class Ctx {{ public {ty} Db; }}")
    };
    let (_dir, graph) = scan(&[
        ("A/Ctx.cs", &context("Foo")),
        ("B/Ctx.cs", &context("Bar")),
        ("B/U.cs", "class U { void M(Ctx c) { c.Db.Run(); } }"),
    ]);
    assert_calls(&graph, "B/U.cs::U.M", &[("B/Ctx.cs::Bar.Run", Exact)]);
}

#[test]
fn a_nullable_struct_is_not_the_struct() {
    let (_dir, graph) = scan(&[(
        "Price.cs",
        r#"public interface IMoney { }
public class Item { public Price Price; }
public record struct Price(decimal Value) : IMoney { public void Check() { } }
public class A
{
    Price? Found { get; set; }
    void Box(IMoney m) { }
    void Box(object o) { }
    void Save(Price p) { }
    void Save(decimal d) { }
    void Two(Price p) { }
    void Two(Price? p) { }
    void Use(Price? p) { p.Value.Check(); Save(p.Value); Two(p); Two(p.Value); }
    void Default(Price? p) { Two(p ?? throw null); Two(Found ?? Two()); }
    void Conditional(Price? p, Item i) { p?.Check(); Two(i?.Price); }
    void Boxed(Price? p) { Box(p); }
}
"#,
    )]);
    let two = ("Price.cs::A.Two(Price p)", Exact);
    let calls = [
        ("Price.cs::Price.Check", Exact),
        ("Price.cs::A.Save(Price p)", Exact),
        ("Price.cs::A.Two(Price? p)", Exact),
        two,
    ];
    assert_calls(&graph, "Price.cs::A.Use", &calls);
    let external = ("ext::Two", External);
    assert_calls(&graph, "Price.cs::A.Default", &[two, two, external]);
    let conditional = [
        ("Price.cs::Price.Check", Exact),
        ("Price.cs::A.Two(Price? p)", Exact),
    ];
    assert_calls(&graph, "Price.cs::A.Conditional", &conditional);
    let boxed = ("Price.cs::A.Box(IMoney m)", Exact);
    assert_calls(&graph, "Price.cs::A.Boxed", &[boxed]);
}

#[test]
fn a_generic_method_without_arguments_needs_type_arguments() {
    let (_dir, graph) = scan(&[(
        "Get.cs",
        r#"public class Box<T>() { }
public class A
{
    T Get<T>() => default;
    A Get() => null;
    void Use() { Get(); Get<int>(); new Box<int>(); }
}
"#,
    )]);
    let line = |line: usize| {
        let node = |id: &str| graph.nodes.iter().find(|n| n.id == id && n.line == line);
        let edges = graph.edges.iter().filter(|e| e.line == 6);
        let found = edges.filter(|e| e.confidence == Exact && node(&e.callee_id).is_some());
        found.count()
    };
    assert_eq!([line(5), line(4), line(1)], [1, 1, 1]);
}

#[test]
fn a_receiver_of_unknown_type_is_ignored_when_it_leaves_too_many_guesses() {
    let many = |i| format!("public static void Many(this B{i} b, bool big = true) {{ }}");
    let many: Vec<String> = (0..9).map(many).collect();
    let extensions = format!(
        "public static class E {{
            public static void Many(this IEntity e) {{ }}
            {}
            public static void Few(this A a) {{ }}
            public static void Few(this B b, int c = 0) {{ }}
        }}",
        many.join("\n")
    );
    let (_dir, graph) = scan(&[
        ("E.cs", &extensions),
        (
            "U.cs",
            "class U { void M() { var p = Framework.Find(); p.Many(); p.Few(); } }",
        ),
    ]);
    let calls = [
        ("E.cs::E.Many(this IEntity e)", Heuristic),
        ("E.cs::E.Few(this A a)", Heuristic),
        ("E.cs::E.Few(this B b, int c = 0)", Heuristic),
        ("ext::*", External),
    ];
    assert_calls(&graph, "U.cs::U.M", &calls);
}

#[test]
fn delegates_kept_in_fields_lead_to_the_methods_stored_in_them() {
    let (_dir, graph) = scan(&[
        (
            "Program.cs",
            r#"using System.Collections.Generic;
public class Program
{
    static readonly List<Command>? Commands = [new("exit", Exit), new Command(/* name */ "echo", Echo)];
    static readonly Command Help = new Command { Name = "help", Run = Program.Help2 };
    static void Main(string[] args)
    {
        foreach (var command in Commands) { if (command.Name == args[0]) command.Run(args); }
        Help.Run?.Invoke(args);
        (Help.Run)(args);
        var run = Help.Run;
        run(args);
    }
    static void Other(System.Action run, Job job) { run(); job.Run(1); job.Run(); Framework.Run(); }
    static void Exit(string[] args) { }
    static void Echo(string[] args) { }
    static void Echo(int code, bool loud = false) { }
    static void Help2(string[] args) { }
    static void Unrelated(string[] args) { }
    static void Name() { }
    static void Hook() { var button = new Button(size: 2, hover: Echo); button.Click += Exit; }
}
"#,
        ),
        (
            "Command.cs",
            r#"public record Command(string Name, Action<string[]> Run);
public class Job { public void Run(int id) { } }
public delegate void Handler(string[] args);
public class Button
{
    public Button(Handler hover, int size = 1) { _hover = hover; }
    public event Handler Click;
    private readonly Handler _hover;
    void Press() { Click?.Invoke(null); }
    void Hover() => _hover(null);
}
"#,
        ),
    ]);
    let exit = ("Program.cs::Program.Exit", Heuristic);
    let echo = [
        ("Program.cs::Program.Echo(string[] args)", Heuristic),
        (
            "Program.cs::Program.Echo(int code, bool loud = false)",
            Heuristic,
        ),
    ];
    let help = ("Program.cs::Program.Help2", Heuristic);
    let run = [exit, echo[0], echo[1], help].repeat(4);
    assert_calls(&graph, "Program.cs::Program.Main", &run);
    // A parameter called `run` is not the field, and `Job` and the framework have no such field.
    let job = ("Command.cs::Job.Run", Exact);
    let external = ("ext::*", External);
    let other = [external, job, external, external];
    assert_calls(&graph, "Program.cs::Program.Other", &other);
    assert_calls(&graph, "Command.cs::Button.Press", &[exit]);
    assert_calls(&graph, "Command.cs::Button.Hover", &echo);
    assert!(find_node(&graph, "Program.cs", "Unrelated").is_entry_point);
}

#[test]
fn delegates_kept_in_tables_lead_to_the_methods_stored_in_them() {
    let (_dir, graph) = scan(&[(
        "Shell.cs",
        r#"using System.Collections.Generic;
public class Shell
{
    readonly Dictionary<string, Action> table = new() { ["a"] = A, { "b", /* second */ B } };
    static readonly (string, Action)[] pairs = { ("b", B), ("c", C) };
    void Fill() { this.table["c"] = C; hooks.Add(A); }
    void Index(string name) { table[name](); table[name].Invoke(); }
    void Lookup(string name) { if (table.TryGetValue(name, out var run)) run(); }
    void Loop() { foreach (var (name, run) in pairs) run(); }
    void Hooks() { foreach (var hook in hooks) hook(); }
    void Outside() { System.Action run = null; run(); sizes[0](); table.Value(); }
    void Sizes() { sizes[0] = Size; other.Value = A; }
    int Size => 1;
    void A() { }
    void B() { }
    void C() { }
}
"#,
    )]);
    let [a, b, c] = ["A", "B", "C"].map(|name| (format!("Shell.cs::Shell.{name}"), Heuristic));
    let [a, b, c] = [&a, &b, &c].map(|(name, confidence)| (name.as_str(), *confidence));
    let external = ("ext::*", External);
    let calls = |name: &str, expected: &[(&str, Confidence)]| {
        assert_calls(&graph, &format!("Shell.cs::Shell.{name}"), expected);
    };
    calls("Index", &[a, b, c, a, b, c]);
    calls("Lookup", &[external, a, b, c]);
    calls("Loop", &[b, c]);
    calls("Hooks", &[a]);
    // `run` is another variable here, what is stored in `sizes` is no method, and a dictionary has
    // no field called `Value`.
    calls("Outside", &[external, external]);
}

#[test]
fn an_event_only_leads_to_the_handlers_of_its_own_type() {
    let (_dir, graph) = scan(&[(
        "App.cs",
        r#"public class Clock { public event Action Tick; void Raise() { Tick?.Invoke(); } }
public class Game { public event Action Tick; public void Raise() => Tick(); }
public class Chess : Game { }
public class Alarm
{
    readonly Action Tick;
    Alarm(Action Tick) { this.Tick = Tick ?? OnAlarm; }
    void Raise() => Tick();
    void OnAlarm() { }
}
public class App
{
    void Hook(Clock clock, Chess chess, Framework.Timer timer)
    {
        clock.Tick += OnClock;
        chess.Tick += OnGame;
        timer.Tick += OnTimer;
        var alarm = new Alarm { Tick = OnPreset };
    }
    void OnClock() { }
    void OnGame() { }
    void OnTimer() { }
    void OnPreset() { }
}
"#,
    )]);
    let clock = ("App.cs::App.OnClock", Heuristic);
    assert_calls(&graph, "App.cs::Clock.Raise", &[clock]);
    let game = ("App.cs::App.OnGame", Heuristic);
    assert_calls(&graph, "App.cs::Game.Raise", &[game]);
    let alarm = [
        ("App.cs::Alarm.OnAlarm", Heuristic),
        ("App.cs::App.OnPreset", Heuristic),
    ];
    assert_calls(&graph, "App.cs::Alarm.Raise", &alarm);
}

#[test]
fn a_delegate_read_from_an_object_belongs_to_the_type_of_the_object() {
    let (_dir, graph) = scan(&[(
        "App.cs",
        r#"public class Clock { public event Action Tick; public Action Execute; }
public class Game
{
    public event Action Tick;
    bool Execute() => true;
    void Invoke(Clock clock) { clock.Tick?.Invoke(); clock?.Tick?.Invoke(); }
    void Paren(Clock clock) { (clock.Tick)(); clock.Tick.Invoke(); }
    void Local(Clock clock) { var tick = clock?.Tick; tick(); tick?.Invoke(); }
    void Method(Clock clock) { clock.Execute?.Invoke(); }
}
public class Settings { public Clock Clock { get; set; } }
public class App
{
    Action Execute, Tick;
    void Hook(Clock clock, Game game) { clock.Tick += OnClock; game.Tick += OnGame; }
    void With(Clock clock) { var other = clock with { Execute = OnExecute }; }
    void Nested() { var settings = new Settings { Clock = { Execute = OnNested } }; }
    void Own() { Tick(); Execute(); }
    void OnClock() { }
    void OnGame() { }
    void OnExecute() { }
    void OnNested() { }
}
"#,
    )]);
    let clock = ("App.cs::App.OnClock", Heuristic);
    for name in ["Invoke", "Paren", "Local"] {
        assert_calls(&graph, &format!("App.cs::Game.{name}"), &[clock, clock]);
    }
    let execute = ["App.cs::App.OnExecute", "App.cs::App.OnNested"];
    assert_calls(
        &graph,
        "App.cs::Game.Method",
        &execute.map(|id| (id, Heuristic)),
    );
    let external = ("ext::*", External);
    assert_calls(&graph, "App.cs::App.Own", &[external, external]);
}

#[test]
fn types_of_one_name_keep_the_arguments_of_their_constructors_apart() {
    let relay = "class Relay { readonly Action run; public Relay(Action run) { this.run = run; } \
                 public void Execute() => run(); }";
    let sources = [
        format!("namespace Ui; {relay}"),
        format!(
            "namespace Ui; {}",
            relay.replace("class Relay", "class Relay<T>")
        ),
        format!("namespace Net; {relay}"),
        format!("namespace Net; class Outer {{ {relay} }}"),
    ];
    let app = r#"using Ui;
class None { public None(Action run) { } }
class App
{
    Action run;
    Relay plain = new(Plain);
    void Make()
    {
        var generic = new Relay<int>(run: Generic);
        var net = new Net.Relay(Net);
        var nested = new Net.Outer.Relay(Nested);
        var none = new None(Lost);
        run();
    }
    static void Plain() { }
    static void Generic() { }
    static void Net() { }
    static void Nested() { }
    static void Lost() { }
}
"#;
    let [plain, generic, net, nested] = sources.each_ref().map(String::as_str);
    let (_dir, graph) = scan(&[
        ("Plain.cs", plain),
        ("Generic.cs", generic),
        ("Net.cs", net),
        ("Nested.cs", nested),
        ("App.cs", app),
    ]);
    let caller = "Relay.Execute";
    assert_calls(
        &graph,
        &format!("Plain.cs::{caller}"),
        &[("App.cs::App.Plain", Heuristic)],
    );
    assert_calls(
        &graph,
        &format!("Generic.cs::{caller}"),
        &[("App.cs::App.Generic", Heuristic)],
    );
    assert_calls(
        &graph,
        &format!("Net.cs::{caller}"),
        &[("App.cs::App.Net", Heuristic)],
    );
    assert_calls(
        &graph,
        &format!("Nested.cs::Outer.{caller}"),
        &[("App.cs::App.Nested", Heuristic)],
    );
    // Its constructor has no field for it, and least of all is it kept in the caller's own.
    assert!(find_node(&graph, "App.cs", "Lost").is_entry_point);
}

#[test]
fn a_primary_constructor_parameter_keeps_a_delegate_but_is_no_member() {
    let (_dir, graph) = scan(&[(
        "App.cs",
        r#"public class Foo { public void Go() { } }
public class Bar { public void Go() { } }
public class Base { protected Bar dep = new Bar(); }
public class Derived(Foo dep) : Base { void Call() { this.dep.Go(); } }
public class Session(Foo? foo)
{
    private readonly Foo foo = foo ?? new Foo();
    void Start() { this.foo.Go(); }
}
public class Job(Action run) { void Execute() => run(); }
public record Step(Action Run, Action Undo);
public class App
{
    void Make() { new Job(OnRun); }
    void Chain(Step step) { var other = step with { Run = OnRun } with { Undo = OnUndo }; }
    void Undo(Step step) { step.Undo(); }
    void OnRun() { }
    void OnUndo() { }
}
"#,
    )]);
    assert_calls(&graph, "App.cs::Derived.Call", &[("App.cs::Bar.Go", Exact)]);
    assert_calls(
        &graph,
        "App.cs::Session.Start",
        &[("App.cs::Foo.Go", Exact)],
    );
    assert_calls(
        &graph,
        "App.cs::Job.Execute",
        &[("App.cs::App.OnRun", Heuristic)],
    );
    assert_calls(
        &graph,
        "App.cs::App.Undo",
        &[("App.cs::App.OnUndo", Heuristic)],
    );
}
