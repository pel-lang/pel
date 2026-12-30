use super::{literals::Tables, plain, BTreeSet, Flow, Render, Slot};
use crate::flow::{Item, Names, Term};
use std::cell::{OnceCell, RefCell};
use std::fmt::Write;

const INLINE: usize = 96;

pub(super) struct Terms<'a> {
    pub(super) graph: &'a Flow,
    tag: String,
    heap: &'a BTreeSet<usize>,
    tables: &'a Tables,
    shown: Vec<OnceCell<String>>,
    definitions: RefCell<Vec<String>>,
}

impl<'a> Terms<'a> {
    pub(super) fn new(
        graph: &'a Flow,
        heap: &'a BTreeSet<usize>,
        tag: &str,
        tables: &'a Tables,
    ) -> Self {
        Self {
            graph,
            tag: if tag.is_empty() {
                String::new()
            } else {
                format!("{tag}_")
            },
            heap,
            tables,
            shown: vec![OnceCell::new(); graph.nodes.len()],
            definitions: RefCell::default(),
        }
    }

    pub(super) fn names(&self) -> Vec<String> {
        (0..self.definitions.borrow().len())
            .map(|i| format!("source_term{}{i}_def", self.tag))
            .collect()
    }

    pub(super) fn definitions(self) -> String {
        self.definitions.into_inner().concat()
    }

    fn bind(&self, x: Term, text: &str) -> String {
        let mut definitions = self.definitions.borrow_mut();
        let name = format!("source_term{}{}", self.tag, definitions.len());
        let mut args = String::from("r h");
        let mut typed = String::from("(r:num -> num) (h:num -> num)");
        args.push_str(&self.tables.args);
        typed.push_str(&self.tables.typed);
        for &p in &self.graph.free[x.0] {
            let ty = if self.heap.contains(&p) {
                "num -> num"
            } else {
                "num"
            };
            let param = self
                .graph
                .labels
                .get(&p)
                .cloned()
                .unwrap_or_else(|| plain(Slot::Param(p)));
            write!(args, " {param}").unwrap();
            write!(typed, " ({param}:{ty})").unwrap();
        }
        definitions.push(format!("define {name} {typed} = {text};\n"));
        format!("({name} {args})")
    }

    pub(super) fn justify(
        &self,
        emitted: &Flow,
        block: usize,
        apply: &str,
        prefix: &str,
        count: usize,
        result: &str,
    ) -> String {
        let mut facts = String::new();
        let mut rules = self.names();
        let mut at = Some(block);
        while let Some(k) = at {
            for (i, item) in emitted.blocks[k].items.iter().enumerate() {
                if let Item::Forward(fact, _) = item {
                    let name = format!("source_read{k}_{i}");
                    let statement = emitted.state(*fact, &plain);
                    write!(facts, "have {name} \"{statement}\" {{ assumption }}; ").unwrap();
                    rules.push(name);
                }
            }
            at = emitted.blocks[k].above;
        }
        let rules = rules.join(", ");
        let solve = "simp | arith | { diffs; arith }";
        let check = if rules.is_empty() {
            format!("{{ assumption | {solve} }}")
        } else {
            format!(
                "{{ assumption | {{ unfold [{rules}]; {{ assumption | {solve} }} }} | {solve} }}"
            )
        };
        let checks = if prefix.is_empty() {
            format!(" >> {check}")
        } else {
            format!(" {check}").repeat(count - 1)
        };
        let step = format!("{apply}{prefix}{checks}");
        if rules.is_empty() {
            return step;
        }
        let forwarded = if facts.is_empty() { "" } else { " | close" };
        format!("{facts}have source_step \"{result}\" {{ {step} }}; unfold_at source_step [{rules}]; {{ assumption | {{ unfold [{rules}]; assumption }}{forwarded} }}")
    }
}

impl Render for Terms<'_> {
    fn flow(&self) -> &Flow {
        self.graph
    }

    fn show(&self, x: Term, names: Names) -> String {
        self.shown[x.0]
            .get_or_init(|| {
                let text = self.describe(x, names);
                if text.len() > INLINE {
                    self.bind(x, &text)
                } else {
                    text
                }
            })
            .clone()
    }
}
