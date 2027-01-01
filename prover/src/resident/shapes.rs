use crate::tactic::Facts;
use pel_hol::term::{const_type, type_arity, FxMap, Kind, Name, Term, Type};
use pel_hol::thm::{events_from, Event, Thm};

pub(super) type Id = u32;

#[derive(Hash, Eq, PartialEq)]
enum Node {
    TyVar(Id),
    Type(Id, Box<[Id]>),
    Var(Id, Id),
    Const(Id, Id),
    Bound(u32, Id),
    App(Id, Id),
    Abs(Id, Id),
    Fact(Id, Box<[Id]>),
    Typedef(Id, Id, Id),
    Rules(Box<[Id]>),
}

#[derive(Default)]
pub(super) struct Arena {
    nodes: FxMap<Node, Id>,
    names: FxMap<Box<str>, Id>,
    bytes: usize,
}

impl Arena {
    fn name(&mut self, name: &str) -> Id {
        if let Some(&n) = self.names.get(name) {
            return n;
        }
        let n = self.names.len() as Id;
        self.names.insert(name.into(), n);
        self.bytes += 48 + name.len();
        n
    }

    fn intern(&mut self, node: Node) -> Id {
        let n = self.nodes.len() as Id;
        *self.nodes.entry(node).or_insert_with_key(|node| {
            self.bytes += 64;
            if let Node::Type(_, args) | Node::Fact(_, args) | Node::Rules(args) = node {
                self.bytes += std::mem::size_of_val(&args[..]);
            }
            n
        })
    }

    pub fn bytes(&self) -> usize {
        self.bytes
    }
}

#[derive(Default)]
pub(super) struct Shapes {
    pub arena: Arena,
    types: FxMap<Type, Id>,
    terms: FxMap<*const Kind, (Term, Id)>,
    declarations: FxMap<Name, Event>,
    events: usize,
    reads: FxMap<(char, Id), Id>,
    rules: Option<(Vec<Thm>, Id)>,
}

impl Shapes {
    fn ty(&mut self, t: &Type) -> Id {
        if let Some(&id) = self.types.get(t) {
            return id;
        }
        let row = match t {
            Type::Var(name) => Node::TyVar(self.arena.name(name)),
            Type::App(name, args) => Node::Type(
                self.arena.name(name),
                args.iter().map(|a| self.ty(a)).collect(),
            ),
        };
        let id = self.arena.intern(row);
        self.types.insert(t.clone(), id);
        id
    }

    pub fn term(&mut self, term: &Term) -> Id {
        let key = std::ptr::from_ref(term.kind());
        if let Some((_, id)) = self.terms.get(&key) {
            return *id;
        }
        let row = match term.kind() {
            Kind::Var(n) => Node::Var(self.arena.name(n), self.ty(term.ty())),
            Kind::Const(n) => Node::Const(self.arena.name(n), self.ty(term.ty())),
            Kind::Bound(i) => Node::Bound(*i, self.ty(term.ty())),
            Kind::App(f, x) => Node::App(self.term(f), self.term(x)),
            Kind::Abs(_, body) => Node::Abs(self.ty(term.ty()), self.term(body)),
        };
        let id = self.arena.intern(row);
        self.terms.insert(key, (term.clone(), id));
        id
    }

    pub fn fact(&mut self, th: &Thm) -> Id {
        let id = self.term(th.concl());
        let hyps = th.hyps().iter().map(|t| self.term(t)).collect();
        self.arena.intern(Node::Fact(id, hyps))
    }

    pub fn rules(&mut self, rules: &[Thm]) -> Id {
        if let Some((known, id)) = &self.rules {
            if known.len() == rules.len()
                && known
                    .iter()
                    .zip(rules)
                    .all(|(a, b)| std::ptr::eq(a.step(), b.step()))
            {
                return *id;
            }
        }
        let terms = rules.iter().map(|th| self.fact(th)).collect();
        let id = self.arena.intern(Node::Rules(terms));
        self.rules = Some((rules.to_vec(), id));
        id
    }

    pub fn binding(&mut self, name: &str, facts: &Facts) -> [Id; 3] {
        [
            facts.get(name).map(|th| self.fact(th)).unwrap_or(Id::MAX),
            const_type(name).map(|ty| self.ty(&ty)).unwrap_or(Id::MAX),
            type_arity(name)
                .and_then(|n| Id::try_from(n).ok())
                .unwrap_or(Id::MAX),
        ]
    }

    fn declaration(&mut self, name: &str) -> Option<Event> {
        if !self.declarations.contains_key(name) {
            for e in events_from(self.events) {
                self.events += 1;
                let n = match &e {
                    Event::Define(n, _) | Event::TypeDef { name: n, .. } => n,
                };
                self.declarations.insert(n.clone(), e);
            }
        }
        self.declarations.get(name).cloned()
    }

    pub fn read(
        &mut self,
        (kind, name): &(char, String),
        facts: &Facts,
    ) -> Option<Id> {
        let key = (*kind, self.arena.name(name));
        if let Some(&id) = self.reads.get(&key) {
            return Some(id);
        }
        let id = match kind {
            'c' => self.ty(&const_type(name)?),
            'f' => self.fact(facts.get(name).filter(|th| crate::units::imported(name, th))?),
            'd' | 't' => match self.declaration(name)? {
                Event::Define(_, t) if *kind == 'd' => self.term(&t),
                Event::TypeDef {
                    abs, rep, witness, ..
                } if *kind == 't' => {
                    let row = Node::Typedef(
                        self.arena.name(&abs),
                        self.arena.name(&rep),
                        self.fact(&witness),
                    );
                    self.arena.intern(row)
                }
                _ => return None,
            },
            _ => return None,
        };
        self.reads.insert(key, id);
        Some(id)
    }
}
