mod build;
mod emit;
mod infer;
mod linear;
mod proof;

use crate::model::{Cmp, Reason, Region, Size};
use std::collections::{BTreeMap, BTreeSet, HashMap};

pub use build::build;

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Term(pub usize);

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum Node {
    Num(u64),
    Arg(usize),
    Param(usize),
    Load(Region, Term, Size),
    Add(Term, Term),
    Sub(Term, Term),
    Mul(Term, Term),
}

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub struct Fact(pub Term, pub Cmp, pub Term);

impl Fact {
    fn invert(self) -> Self {
        Self(self.0, self.1.invert(), self.2)
    }
}

#[derive(Copy, Clone, Debug)]
enum Item {
    Need(usize, Reason, Fact),
    Typed(Term, Fact),
}

impl Item {
    fn fact(self) -> Fact {
        match self {
            Self::Need(_, _, fact) | Self::Typed(_, fact) => fact,
        }
    }
}

#[derive(Clone, Debug, Default)]
enum End {
    #[default]
    Open,
    Jump(usize, Vec<Term>),
    Branch(Fact, usize, usize),
    Return(usize, Term),
}

#[derive(Clone, Debug, Default)]
struct Block {
    params: Vec<usize>,
    above: Option<usize>,
    via: Option<Fact>,
    entries: Vec<usize>,
    inferred: Vec<Fact>,
    items: Vec<Item>,
    loops: Vec<usize>,
    rank: Option<(Term, Term)>,
    end: End,
}

impl Block {
    fn targets(&self) -> Vec<usize> {
        match &self.end {
            End::Jump(to, _) => vec![*to],
            End::Branch(_, yes, no) => vec![*yes, *no],
            End::Open | End::Return(..) => Vec::new(),
        }
    }
}

pub struct Flow {
    nodes: Vec<Node>,
    ids: HashMap<Node, Term>,
    free: Vec<BTreeSet<usize>>,
    blocks: Vec<Block>,
    order: Vec<usize>,
    params: usize,
    globals: Vec<Fact>,
}

pub struct Unit {
    pub image: Vec<u8>,
    pub listing: String,
    pub reference: String,
    pub demands: String,
    pub source: String,
    pub candidate: String,
    pub origins: String,
}

impl Flow {
    fn node(&self, x: Term) -> Node {
        self.nodes[x.0]
    }

    fn number(&self, x: Term) -> Option<u64> {
        match self.node(x) {
            Node::Num(n) => Some(n),
            _ => None,
        }
    }

    fn term(&mut self, node: Node) -> Term {
        let folded = match node {
            Node::Add(a, b) => self
                .number(a)
                .zip(self.number(b))
                .and_then(|(a, b)| a.checked_add(b)),
            Node::Sub(a, b) => self
                .number(a)
                .zip(self.number(b))
                .and_then(|(a, b)| a.checked_sub(b)),
            Node::Mul(a, b) => self
                .number(a)
                .zip(self.number(b))
                .and_then(|(a, b)| a.checked_mul(b)),
            _ => None,
        };
        let node = match folded {
            Some(n) => Node::Num(n),
            None => match node {
                Node::Add(a, b) if self.number(b) == Some(0) => return a,
                Node::Add(a, b) if self.number(a) == Some(0) => return b,
                Node::Sub(a, b) if self.number(b) == Some(0) => return a,
                Node::Add(a, b) if self.number(a).is_some() => Node::Add(b, a),
                node => node,
            },
        };
        if let Some(&x) = self.ids.get(&node) {
            return x;
        }
        let x = Term(self.nodes.len());
        self.free.push(match node {
            Node::Num(_) | Node::Arg(_) => BTreeSet::new(),
            Node::Param(p) => BTreeSet::from([p]),
            Node::Load(_, index, _) => self.free[index.0].clone(),
            Node::Add(a, b) | Node::Sub(a, b) | Node::Mul(a, b) => {
                &self.free[a.0] | &self.free[b.0]
            }
        });
        self.nodes.push(node);
        self.ids.insert(node, x);
        x
    }

    fn constant(&mut self, n: u64) -> Term {
        self.term(Node::Num(n))
    }

    fn replace(&mut self, x: Term, with: &BTreeMap<usize, Term>) -> Term {
        match self.node(x) {
            Node::Num(_) | Node::Arg(_) => x,
            Node::Param(p) => with.get(&p).copied().unwrap_or(x),
            Node::Load(region, index, size) => {
                let index = self.replace(index, with);
                self.term(Node::Load(region, index, size))
            }
            Node::Add(a, b) => {
                let (a, b) = (self.replace(a, with), self.replace(b, with));
                self.term(Node::Add(a, b))
            }
            Node::Sub(a, b) => {
                let (a, b) = (self.replace(a, with), self.replace(b, with));
                self.term(Node::Sub(a, b))
            }
            Node::Mul(a, b) => {
                let (a, b) = (self.replace(a, with), self.replace(b, with));
                self.term(Node::Mul(a, b))
            }
        }
    }

    fn replace_fact(&mut self, fact: Fact, with: &BTreeMap<usize, Term>) -> Fact {
        Fact(
            self.replace(fact.0, with),
            fact.1,
            self.replace(fact.2, with),
        )
    }

    fn mentions(&self, x: Term, out: &mut BTreeSet<usize>) {
        out.extend(&self.free[x.0]);
    }

    fn within(&self, fact: Fact, scope: &BTreeSet<usize>) -> bool {
        self.free[fact.0 .0].is_subset(scope) && self.free[fact.2 .0].is_subset(scope)
    }

    fn touches(&self, fact: Fact, scope: &BTreeSet<usize>) -> bool {
        !self.free[fact.0 .0].is_disjoint(scope) || !self.free[fact.2 .0].is_disjoint(scope)
    }

    fn scope(&self, fact: Fact) -> BTreeSet<usize> {
        let mut out = BTreeSet::new();
        self.mentions(fact.0, &mut out);
        self.mentions(fact.2, &mut out);
        out
    }

    fn facts_before(&self, block: usize) -> Vec<Fact> {
        let mut chain = Vec::new();
        let mut at = Some(block);
        while let Some(k) = at {
            chain.push(k);
            at = self.blocks[k].above;
        }
        let mut out = Vec::new();
        for &k in chain.iter().rev() {
            let b = &self.blocks[k];
            out.extend(b.via);
            out.extend(&b.inferred);
            if k != block {
                out.extend(b.items.iter().map(|i| i.fact()));
            }
        }
        out
    }

    fn facts_after(&self, block: usize) -> Vec<Fact> {
        let mut out = self.facts_before(block);
        out.extend(self.blocks[block].items.iter().map(|i| i.fact()));
        out
    }

    fn edges(&self, to: usize) -> Vec<(usize, BTreeMap<usize, Term>)> {
        self.blocks[to]
            .entries
            .iter()
            .map(|&from| {
                let map = match &self.blocks[from].end {
                    End::Jump(_, args) => self.blocks[to]
                        .params
                        .iter()
                        .copied()
                        .zip(args.iter().copied())
                        .collect(),
                    _ => BTreeMap::new(),
                };
                (from, map)
            })
            .collect()
    }
}

pub fn compile(src: &str) -> Result<Unit, String> {
    let function = crate::parse::parse(src)?;
    let law = crate::model::declare(&function)?;
    if law.reduction.is_some() {
        return Err("the control graph does not support folds yet".into());
    }
    let mut flow = build(&function)?;
    flow.infer();
    let code = flow.emit()?;
    proof::unit(&mut flow, &law, &code)
}
