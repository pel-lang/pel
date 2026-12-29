use std::collections::HashMap;

pub type Id = usize;
pub const ZERO: Id = 0;
pub const FULL: Id = 1;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Node {
    Mask(u64),
    Branch { var: usize, no: Id, yes: Id },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Op {
    And,
    Or,
    Xor,
}

impl Op {
    pub fn eval(self, x: u64, y: u64) -> u64 {
        match self {
            Self::And => x & y,
            Self::Or => x | y,
            Self::Xor => x ^ y,
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub struct Step {
    pub op: Op,
    pub x: Id,
    pub y: Id,
    pub result: Id,
}

#[derive(Clone, Copy, Debug, Hash, Eq, PartialEq)]
pub enum Projection {
    Clear,
    Any,
    All,
}

pub struct Diagram {
    supports: Vec<u64>,
    reduced: HashMap<(Id, u64, Projection), Id>,
    limit: usize,
    nodes: Vec<Node>,
    unique: HashMap<Node, Id>,
    memo: HashMap<(Op, Id, Id), Id>,
    steps: Vec<Step>,
}

impl Diagram {
    pub fn new(limit: usize) -> Self {
        let initial = [Node::Mask(0), Node::Mask(u64::MAX)];
        Self {
            limit,
            supports: vec![0; 2],
            reduced: HashMap::new(),
            nodes: initial.to_vec(),
            unique: HashMap::from([(initial[0], ZERO), (initial[1], FULL)]),
            memo: HashMap::new(),
            steps: vec![],
        }
    }

    pub fn node(&self, id: Id) -> Node {
        self.nodes[id]
    }

    pub fn steps(&self) -> &[Step] {
        &self.steps
    }

    pub fn size(&self) -> usize {
        self.nodes.len()
    }

    pub fn top(&self, id: Id) -> usize {
        match self.node(id) {
            Node::Mask(_) => usize::MAX,
            Node::Branch { var, .. } => var,
        }
    }

    pub fn branches(&self, id: Id, at: usize) -> (Id, Id) {
        assert!(at <= self.top(id));
        match self.node(id) {
            Node::Branch { var, no, yes } if var == at => (no, yes),
            _ => (id, id),
        }
    }

    fn intern(&mut self, node: Node) -> Option<Id> {
        if let Some(&n) = self.unique.get(&node) {
            return Some(n);
        }
        if self.nodes.len() >= self.limit {
            return None;
        }
        let id = self.nodes.len();
        let vars = match node {
            Node::Mask(_) => 0,
            Node::Branch { var, no, yes } => self.supports[no] | self.supports[yes] | (1u64 << var),
        };
        self.supports.push(vars);
        self.nodes.push(node);
        self.unique.insert(node, id);
        Some(id)
    }

    pub fn mask(&mut self, bits: u64) -> Option<Id> {
        self.intern(Node::Mask(bits))
    }

    pub fn input(&mut self, var: usize) -> Option<Id> {
        if var >= 64 {
            return None;
        }
        self.branch(var, ZERO, FULL)
    }

    fn branch(&mut self, var: usize, no: Id, yes: Id) -> Option<Id> {
        if no == yes {
            return Some(no);
        }
        assert!(var < self.top(no).min(self.top(yes)));
        self.intern(Node::Branch { var, no, yes })
    }

    pub fn support(&self, id: Id) -> u64 {
        self.supports[id]
    }

    pub fn project(&mut self, id: Id, vars: u64, kind: Projection) -> Option<Id> {
        let vars = vars & self.support(id);
        if vars == 0 {
            return Some(id);
        }
        let key = (id, vars, kind);
        if let Some(&v) = self.reduced.get(&key) {
            return Some(v);
        }
        if self.reduced.len() >= self.limit {
            return None;
        }
        let Node::Branch { var, no, yes } = self.node(id) else {
            unreachable!()
        };
        let low = self.project(no, vars, kind)?;
        let remove = vars & (1 << var) != 0;
        let next = if remove && kind == Projection::Clear {
            low
        } else {
            let high = self.project(yes, vars, kind)?;
            if !remove {
                self.branch(var, low, high)?
            } else if low == high {
                low
            } else {
                let gate = match kind {
                    Projection::Any => Op::Or,
                    Projection::All => Op::And,
                    Projection::Clear => unreachable!(),
                };
                self.apply(gate, low, high)?
            }
        };
        self.reduced.insert(key, next);
        Some(next)
    }

    pub fn apply(&mut self, op: Op, x: Id, y: Id) -> Option<Id> {
        if let Some(&result) = self.memo.get(&(op, x, y)) {
            return Some(result);
        }
        if self.steps.len() >= self.limit {
            return None;
        }
        let result = match (self.node(x), self.node(y)) {
            (Node::Mask(a), Node::Mask(b)) => self.mask(op.eval(a, b))?,
            _ => {
                let var = self.top(x).min(self.top(y));
                let (xl, xh) = self.branches(x, var);
                let (yl, yh) = self.branches(y, var);
                let no = self.apply(op, xl, yl)?;
                let yes = self.apply(op, xh, yh)?;
                self.branch(var, no, yes)?
            }
        };
        if self.steps.len() >= self.limit {
            return None;
        }
        self.steps.push(Step { op, x, y, result });
        self.memo.insert((op, x, y), result);
        Some(result)
    }
}
