use super::{Block, End, Fact, Flow, Item, Node, Term};
use crate::model::{Cmp, Reason, Region, Size, Width};
use crate::parse::{Condition, Expr, Function, Guard, Line, Stmt};
use std::collections::{BTreeMap, HashMap};

type Tag = Option<Width>;

#[derive(Clone)]
struct Slot {
    term: Term,
    tag: Tag,
    mutable: bool,
}

#[derive(Clone)]
struct Cursor {
    block: usize,
    names: BTreeMap<String, Slot>,
}

struct Loop {
    header: usize,
    counter: Option<Term>,
    carried: Vec<String>,
    outside: BTreeMap<String, Slot>,
    exits: Vec<Cursor>,
}

struct Builder<'a> {
    function: &'a Function,
    flow: Flow,
    loops: Vec<Loop>,
    pure: bool,
    line: usize,
}

fn tag(width: Width) -> Tag {
    match width {
        Width::Bool | Width::Enum(_) => Some(width),
        Width::Byte | Width::Word => None,
    }
}

fn assigned(lines: &[Line], out: &mut Vec<String>) {
    for Line(_, stmt) in lines {
        match stmt {
            Stmt::Set(name, _) if !out.contains(name) => out.push(name.clone()),
            Stmt::If(_, a, b) => {
                assigned(a, out);
                assigned(b, out);
            }
            Stmt::For(_, _, _, body) | Stmt::While(_, body) => assigned(body, out),
            _ => {}
        }
    }
}

fn brief(rest: &[Line]) -> bool {
    rest.len() <= 3
        && matches!(rest.last(), Some(Line(_, Stmt::Return(_))))
        && rest[..rest.len() - 1]
            .iter()
            .all(|line| matches!(line.1, Stmt::Let(..) | Stmt::Set(..)))
}

pub fn build(function: &Function) -> Result<Flow, String> {
    let mut b = Builder {
        function,
        flow: Flow {
            nodes: Vec::new(),
            ids: HashMap::new(),
            free: Vec::new(),
            blocks: Vec::new(),
            order: Vec::new(),
            params: 0,
            globals: Vec::new(),
        },
        loops: Vec::new(),
        pure: true,
        line: 1,
    };
    b.run().map_err(|e| format!("line {}: {e}", b.line))?;
    Ok(b.flow)
}

impl Builder<'_> {
    fn run(&mut self) -> Result<(), String> {
        let f = self.function;
        f.signature.validate()?;
        if f.signature.has_writes() {
            return Err("the control graph does not support writable slices yet".into());
        }
        let max = self.flow.constant(u64::MAX);
        let mut names = BTreeMap::new();
        for buffer in &f.signature.buffers {
            let n = self.flow.term(Node::Arg(buffer.region.length()));
            self.flow.globals.push(Fact(n, Cmp::Le, max));
        }
        for scalar in &f.signature.scalars {
            let term = self.flow.term(Node::Arg(scalar.slot));
            let limit = match scalar.width {
                Width::Word => u64::MAX,
                Width::Byte => 255,
                Width::Bool => 1,
                Width::Enum(k) => f.enums[k].variants.len() as u64 - 1,
            };
            let limit = self.flow.constant(limit);
            self.flow.globals.push(Fact(term, Cmp::Le, limit));
            names.insert(
                scalar.name.clone(),
                Slot {
                    term,
                    tag: tag(scalar.width),
                    mutable: false,
                },
            );
        }
        let entry = self.block(None, None);
        let cursor = Cursor {
            block: entry,
            names,
        };
        for (_, c) in &f.requires {
            if let Ok(fact) = self.condition(&cursor, c) {
                self.flow.globals.push(fact);
            }
        }
        self.pure = false;
        self.start(entry);
        if self.lines(cursor, &f.body)?.is_some() {
            return Err("missing return on this path".into());
        }
        Ok(())
    }

    fn block(&mut self, above: Option<usize>, via: Option<Fact>) -> usize {
        let loops = self.loops.iter().map(|l| l.header).collect();
        self.flow.blocks.push(Block {
            above,
            via,
            loops,
            ..Block::default()
        });
        self.flow.blocks.len() - 1
    }

    fn start(&mut self, block: usize) {
        self.flow.order.push(block);
    }

    fn param(&mut self, block: usize) -> Term {
        let p = self.flow.params;
        self.flow.params += 1;
        self.flow.blocks[block].params.push(p);
        self.flow.term(Node::Param(p))
    }

    fn finish(&mut self, block: usize, end: End) -> Result<(), String> {
        if self.flow.blocks.len() > 4096 || self.flow.nodes.len() > 1 << 16 {
            return Err("function exceeds the control graph budget".into());
        }
        self.flow.blocks[block].end = end;
        for to in self.flow.blocks[block].targets() {
            self.flow.blocks[to].entries.push(block);
        }
        Ok(())
    }

    fn need(&mut self, block: usize, why: Reason, fact: Fact) {
        if self.pure {
            return;
        }
        let trivial = match (self.flow.number(fact.0), self.flow.number(fact.2)) {
            (Some(a), Some(b)) => fact.1.test(a, b),
            _ => fact.0 == fact.2 && fact.1.test(0, 0),
        };
        let items = &self.flow.blocks[block].items;
        if !trivial && !items.iter().any(|i| i.fact() == fact) {
            self.flow.blocks[block]
                .items
                .push(Item::Need(self.line, why, fact));
        }
    }

    fn scalar(&mut self, s: &Cursor, e: &Expr) -> Result<Term, String> {
        match self.expr(s, e)? {
            (x, None) => Ok(x),
            _ => Err("expected a number".into()),
        }
    }

    fn region(&self, name: &str) -> Result<Region, String> {
        self.function
            .signature
            .buffer(name)
            .map(|b| b.region)
            .ok_or_else(|| format!("unknown input slice '{name}'"))
    }

    fn expr(&mut self, s: &Cursor, e: &Expr) -> Result<(Term, Tag), String> {
        let node = match e {
            Expr::Num(n) => Node::Num(*n),
            Expr::Variant(width, n) => return Ok((self.flow.constant(*n), tag(*width))),
            Expr::Name(name) => {
                let slot = s
                    .names
                    .get(name)
                    .ok_or_else(|| format!("expected a scalar in scope, found '{name}'"))?;
                return Ok((slot.term, slot.tag));
            }
            Expr::Length(name) => Node::Arg(self.region(name)?.length()),
            Expr::Old(inner) => return self.expr(s, inner),
            Expr::At(name, index, size) => {
                let region = self.region(name)?;
                let index = self.scalar(s, index)?;
                let length = self.flow.term(Node::Arg(region.length()));
                if *size == Size::Byte {
                    self.need(s.block, Reason::Access, Fact(index, Cmp::Lt, length));
                } else {
                    let width = self.flow.constant(size.bytes());
                    let end = self.flow.term(Node::Add(index, width));
                    self.need(s.block, Reason::Access, Fact(end, Cmp::Le, length));
                }
                let value = self.flow.term(Node::Load(region, index, *size));
                if let Ok(limit) = u64::try_from(size.limit() - 1) {
                    let limit = self.flow.constant(limit);
                    let fact = Fact(value, Cmp::Le, limit);
                    let seen = self.flow.facts_after(s.block).contains(&fact);
                    if !self.pure && !seen {
                        self.flow.blocks[s.block]
                            .items
                            .push(Item::Typed(value, fact));
                    }
                }
                return Ok((value, None));
            }
            Expr::Plus(a, b) | Expr::Times(a, b) => {
                let (a, b) = (self.scalar(s, a)?, self.scalar(s, b)?);
                let (node, why) = if matches!(e, Expr::Plus(..)) {
                    (Node::Add(a, b), Reason::Addition)
                } else {
                    (Node::Mul(a, b), Reason::Multiplication)
                };
                let value = self.flow.term(node);
                let max = self.flow.constant(u64::MAX);
                self.need(s.block, why, Fact(value, Cmp::Le, max));
                return Ok((value, None));
            }
            Expr::Minus(a, b) => {
                let (a, b) = (self.scalar(s, a)?, self.scalar(s, b)?);
                self.need(s.block, Reason::Subtraction, Fact(b, Cmp::Le, a));
                Node::Sub(a, b)
            }
            Expr::Predicate(_) => {
                return Err("compare values in a condition or a return statement".into())
            }
            Expr::Slice(..) | Expr::Find(..) | Expr::Matches(..) => {
                return Err("the control graph does not support slice searches yet".into())
            }
        };
        Ok((self.flow.term(node), None))
    }

    fn condition(&mut self, s: &Cursor, c: &Condition) -> Result<Fact, String> {
        let (a, left) = self.expr(s, &c.0)?;
        let (b, right) = self.expr(s, &c.2)?;
        if left != right {
            return Err("incompatible types in comparison".into());
        }
        if left.is_some() && !matches!(c.1, Cmp::Eq | Cmp::Ne) {
            return Err("booleans and enum variants support only equality and inequality".into());
        }
        Ok(Fact(a, c.1, b))
    }

    fn guard(&mut self, s: &Cursor, g: &Guard, yes: usize, no: usize) -> Result<(), String> {
        match g {
            Guard::Test(line, c) => {
                self.line = *line;
                let fact = self.condition(s, c)?;
                self.finish(s.block, End::Branch(fact, yes, no))
            }
            Guard::Not(inner) => self.guard(s, inner, no, yes),
            Guard::And(a, b) | Guard::Or(a, b) => {
                let next = self.block(Some(s.block), None);
                if matches!(g, Guard::And(..)) {
                    self.guard(s, a, next, no)?;
                } else {
                    self.guard(s, a, yes, next)?;
                }
                self.settle(next, s.block);
                self.start(next);
                let s = Cursor {
                    block: next,
                    names: s.names.clone(),
                };
                self.guard(&s, b, yes, no)
            }
        }
    }

    fn settle(&mut self, block: usize, split: usize) {
        self.flow.blocks[block].above = Some(split);
        if let [from] = self.flow.blocks[block].entries[..] {
            if let End::Branch(fact, yes, _) = self.flow.blocks[from].end {
                let via = if yes == block { fact } else { fact.invert() };
                self.flow.blocks[block].above = Some(from);
                self.flow.blocks[block].via = Some(via);
            }
        }
    }

    fn join(
        &mut self,
        split: usize,
        outer: &BTreeMap<String, Slot>,
        mut incoming: Vec<Cursor>,
    ) -> Result<Option<Cursor>, String> {
        for s in &mut incoming {
            s.names.retain(|name, _| outer.contains_key(name));
        }
        if incoming.len() < 2 {
            return Ok(incoming.pop());
        }
        let block = self.block(Some(split), None);
        let mut names = outer.clone();
        let mut args = vec![Vec::new(); incoming.len()];
        for (name, slot) in &mut names {
            let values = incoming
                .iter()
                .map(|s| s.names[name].term)
                .collect::<Vec<_>>();
            if values.iter().all(|&v| v == values[0]) {
                slot.term = values[0];
                continue;
            }
            slot.term = self.param(block);
            for (out, value) in args.iter_mut().zip(values) {
                out.push(value);
            }
        }
        for (s, args) in incoming.iter().zip(args) {
            self.finish(s.block, End::Jump(block, args))?;
        }
        self.start(block);
        Ok(Some(Cursor { block, names }))
    }

    fn lines(&mut self, mut s: Cursor, lines: &[Line]) -> Result<Option<Cursor>, String> {
        for (at, Line(line, stmt)) in lines.iter().enumerate() {
            self.line = *line;
            let rest = &lines[at + 1..];
            match stmt {
                Stmt::Let(name, e, mutable) => {
                    let (term, tag) = self.expr(&s, e)?;
                    if self.function.signature.buffer(name).is_some()
                        || s.names.contains_key(name)
                        || name == "result"
                    {
                        return Err(format!("reserved or repeated binding '{name}'"));
                    }
                    s.names.insert(
                        name.clone(),
                        Slot {
                            term,
                            tag,
                            mutable: *mutable,
                        },
                    );
                }
                Stmt::Set(name, e) => {
                    let (term, tag) = self.expr(&s, e)?;
                    let slot = s
                        .names
                        .get_mut(name)
                        .filter(|slot| slot.mutable)
                        .ok_or_else(|| format!("expected a mutable variable, found '{name}'"))?;
                    if slot.tag != tag {
                        return Err(format!("incompatible type assigned to '{name}'"));
                    }
                    slot.term = term;
                }
                Stmt::Assert(c) => {
                    let fact = self.condition(&s, c)?;
                    self.need(s.block, Reason::Assertion, fact);
                }
                Stmt::Return(e) => {
                    let (term, kind) = self.expr(&s, e)?;
                    if kind != tag(self.function.result) {
                        return Err("incorrect return type".into());
                    }
                    if self.function.result == Width::Byte {
                        let limit = self.flow.constant(255);
                        self.need(s.block, Reason::Byte, Fact(term, Cmp::Le, limit));
                    }
                    self.finish(s.block, End::Return(*line, term))?;
                    return Ok(None);
                }
                Stmt::If(guard, yes, no) => {
                    let split = s.block;
                    let blocks = [self.block(None, None), self.block(None, None)];
                    self.guard(&s, guard, blocks[0], blocks[1])?;
                    let mut ends = Vec::new();
                    let copy = brief(rest);
                    for (block, body) in blocks.into_iter().zip([yes, no]) {
                        self.settle(block, split);
                        self.start(block);
                        let arm = Cursor {
                            block,
                            names: s.names.clone(),
                        };
                        if let Some(mut arm) = self.lines(arm, body)? {
                            if copy {
                                arm.names.retain(|name, _| s.names.contains_key(name));
                                self.lines(arm, rest)?;
                            } else {
                                ends.push(arm);
                            }
                        }
                    }
                    if copy {
                        return Ok(None);
                    }
                    let Some(next) = self.join(split, &s.names, ends)? else {
                        return Ok(None);
                    };
                    s = next;
                }
                Stmt::For(name, lo, hi, body) => {
                    let lo = self.scalar(&s, lo)?;
                    let hi = self.scalar(&s, hi)?;
                    if s.names.contains_key(name) {
                        return Err(format!("reserved or repeated binding '{name}'"));
                    }
                    let (header, carried, mut inside) = self.enter(&s, body, Some(lo))?;
                    let counter = self.flow.blocks[header].params[0];
                    let counter = self.flow.term(Node::Param(counter));
                    self.flow.blocks[header].rank = Some((hi, counter));
                    let fact = Fact(counter, Cmp::Lt, hi);
                    inside.names.insert(
                        name.clone(),
                        Slot {
                            term: counter,
                            tag: None,
                            mutable: false,
                        },
                    );
                    let Some(next) =
                        self.traverse(&s, header, carried, Some(counter), inside, fact, body)?
                    else {
                        return Ok(None);
                    };
                    s = next;
                }
                Stmt::While(c, body) => {
                    let (header, carried, inside) = self.enter(&s, body, None)?;
                    self.loops.push(Loop {
                        header,
                        counter: None,
                        carried: Vec::new(),
                        outside: BTreeMap::new(),
                        exits: Vec::new(),
                    });
                    let fact = self.condition(&inside, c);
                    self.loops.pop();
                    let fact = fact?;
                    let one = self.flow.constant(1);
                    let rank = match fact.1 {
                        Cmp::Lt | Cmp::Ne => (fact.2, fact.0),
                        Cmp::Gt => (fact.0, fact.2),
                        Cmp::Le => (self.flow.term(Node::Add(fact.2, one)), fact.0),
                        Cmp::Ge => (self.flow.term(Node::Add(fact.0, one)), fact.2),
                        Cmp::Eq => return Err("a loop condition must bound its progress".into()),
                    };
                    self.flow.blocks[header].rank = Some(rank);
                    let Some(next) =
                        self.traverse(&s, header, carried, None, inside, fact, body)?
                    else {
                        return Ok(None);
                    };
                    s = next;
                }
                Stmt::Continue => {
                    self.again(&s)?;
                    return Ok(None);
                }
                Stmt::Break => {
                    let scope = self.loops.last_mut().ok_or("break outside a loop")?;
                    s.names.retain(|name, _| scope.outside.contains_key(name));
                    scope.exits.push(s);
                    return Ok(None);
                }
                Stmt::Snapshot(..) | Stmt::Write(..) => {
                    return Err("the control graph does not support memory updates yet".into())
                }
                Stmt::Call(..) | Stmt::BindCall(..) => {
                    return Err("the control graph does not support calls yet".into())
                }
            }
        }
        Ok(Some(s))
    }

    fn enter(
        &mut self,
        s: &Cursor,
        body: &[Line],
        counter: Option<Term>,
    ) -> Result<(usize, Vec<String>, Cursor), String> {
        let header = self.block(Some(s.block), None);
        self.flow.blocks[header].loops.push(header);
        let mut carried = Vec::new();
        assigned(body, &mut carried);
        carried.retain(|name| s.names.contains_key(name));
        let mut names = s.names.clone();
        let mut args = Vec::new();
        if let Some(start) = counter {
            self.param(header);
            args.push(start);
        }
        for name in &carried {
            args.push(s.names[name].term);
            let term = self.param(header);
            names.get_mut(name).ok_or("missing loop variable")?.term = term;
        }
        self.finish(s.block, End::Jump(header, args))?;
        self.start(header);
        Ok((
            header,
            carried,
            Cursor {
                block: header,
                names,
            },
        ))
    }

    #[allow(clippy::too_many_arguments)]
    fn traverse(
        &mut self,
        s: &Cursor,
        header: usize,
        carried: Vec<String>,
        counter: Option<Term>,
        inside: Cursor,
        fact: Fact,
        body: &[Line],
    ) -> Result<Option<Cursor>, String> {
        let after = self.block(None, None);
        self.loops.push(Loop {
            header,
            counter,
            carried: carried.clone(),
            outside: s.names.clone(),
            exits: Vec::new(),
        });
        let block = self.block(None, None);
        self.finish(header, End::Branch(fact, block, after))?;
        self.settle(block, header);
        self.settle(after, header);
        self.start(block);
        let mut outside = s.names.clone();
        for name in &carried {
            outside.insert(name.clone(), inside.names[name].clone());
        }
        let arm = Cursor {
            block,
            names: inside.names,
        };
        if let Some(end) = self.lines(arm, body)? {
            self.again(&end)?;
        }
        let scope = self.loops.pop().ok_or("missing loop scope")?;
        self.start(after);
        let mut ends = vec![Cursor {
            block: after,
            names: outside.clone(),
        }];
        ends.extend(scope.exits);
        self.join(header, &outside, ends)
    }

    fn again(&mut self, s: &Cursor) -> Result<(), String> {
        let scope = self.loops.last().ok_or("continue outside a loop")?;
        let header = scope.header;
        let mut args = Vec::new();
        let counter = scope.counter;
        let carried = scope
            .carried
            .iter()
            .map(|name| s.names[name].term)
            .collect::<Vec<_>>();
        if let Some(counter) = counter {
            let one = self.flow.constant(1);
            let next = self.flow.term(Node::Add(counter, one));
            let max = self.flow.constant(u64::MAX);
            self.need(s.block, Reason::Addition, Fact(next, Cmp::Le, max));
            args.push(next);
        }
        args.extend(carried);
        let (high, low) = self.flow.blocks[header].rank.ok_or("missing loop rank")?;
        let map = self.flow.blocks[header]
            .params
            .iter()
            .copied()
            .zip(args.iter().copied())
            .collect();
        let top = self.flow.replace(high, &map);
        let next = self.flow.replace(low, &map);
        let fact = if top == high {
            Fact(low, Cmp::Lt, next)
        } else if next == low {
            Fact(top, Cmp::Lt, high)
        } else {
            let before = self.flow.term(Node::Add(high, next));
            let after = self.flow.term(Node::Add(top, low));
            Fact(after, Cmp::Lt, before)
        };
        self.need(s.block, Reason::Progress, fact);
        self.finish(s.block, End::Jump(header, args))
    }
}
