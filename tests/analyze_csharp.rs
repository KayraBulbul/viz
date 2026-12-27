use std::fs;
use tempfile::TempDir;
use viz::schema::{Graph, Node, SymbolKind};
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
