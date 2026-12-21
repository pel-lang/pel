use super::*;
use super::super::descriptor::{num, Field};

fn cursor(line: u32, f: &Field, value: Expr) -> Stmt {
    Stmt { line, kind: StmtKind::Store(f.header.clone(), num(line, 1), value) }
}

impl State {
    pub(super) fn local_arena(&mut self, a: Allocation, at: usize, mutable: bool, out: &mut Vec<Stmt>) -> Res<bool> {
        let line = a.line;
        if !mutable {
            return Err(format!("line {line}: create an arena using `with mut`"));
        }
        if self.bound.contains(&a.name) || a.pool == a.name {
            return Err(format!("line {line}: a local arena needs a new name"));
        }
        self.access(line, &a.pool)?;
        self.no_children(line, &a.pool)?;
        self.scalar_value(line, &a.request)?;
        let elem = self.element(&a.pool).filter(|t| matches!(*t, "u8" | "u64"))
            .ok_or_else(|| format!("line {line}: an arena needs a mutable u8 or u64 slice"))?.to_owned();
        let mut success = self.clone();
        let mut failure = self.clone();
        success.bind(line, &a.name, None)?;
        let f = success.records.local(a.name, &elem, at);
        let store = f.storage.as_ref().unwrap();
        success.spent.insert(a.pool.clone(), "lent to an arena");
        success.elements.insert(store.clone(), elem);
        let limit = Expr { line, kind: ExprKind::Len(Box::new(var(line, &a.pool))) };
        out.push(scalar(line, a.count.clone(), a.request));
        out.push(scalar(line, a.end.clone(), limit));
        let fits = bin(line, "<=", var(line, &a.count), var(line, &a.end));
        let mut yes = vec![Stmt { line, kind: StmtKind::Array(f.header.clone(), 3, true) }];
        for (slot, value) in [num(line, 0), var(line, &a.count), var(line, &a.end)].into_iter().enumerate() {
            yes.push(Stmt { line, kind: StmtKind::Store(f.header.clone(), num(line, slot), value) });
        }
        let part = ExprKind::Part(a.pool.clone(), Box::new(num(line, 0)), Box::new(var(line, &a.end)), true);
        yes.push(Stmt { line, kind: StmtKind::Let(false, store.clone(), None, Expr { line, kind: part }) });
        let mut no = vec![];
        let left = success.block(a.success, &mut yes)?;
        success.spent.remove(&a.pool);
        let right = failure.block(a.failure, &mut no)?;
        out.push(Stmt { line, kind: StmtKind::If(fits, yes, no) });
        self.join(line, vec![(success, left), (failure, right)])
    }

    pub(super) fn bump(&self, a: &Allocation, used: Expr, out: &mut Vec<Stmt>, yes: &mut Vec<Stmt>) -> Res<(Owner, Expr)> {
        let line = a.line;
        let f = self.records.arena(&a.pool).ok_or_else(|| format!("line {line}: {} is not an arena", a.pool))?;
        self.scalar_value(line, &used)?;
        let start = format!("{}_base", a.scratch);
        let n = format!("{}_length", a.scratch);
        let initial = match (&used.kind, &a.request.kind) {
            (ExprKind::Num(0), _) => true,
            (ExprKind::Num(n), ExprKind::Num(k)) => n <= k,
            _ => false,
        };
        out.push(scalar(line, n.clone(), used));
        out.push(scalar(line, a.count.clone(), a.request.clone()));
        out.push(scalar(line, start.clone(), f.word(line, 1, false)));
        let room = bin(line, "-", f.word(line, 2, false), var(line, &start));
        let fits = bin(line, "<=", var(line, &a.count), room);
        let fits = if initial { fits } else {
            bin(line, "&&", bin(line, "<=", var(line, &n), var(line, &a.count)), fits)
        };
        let next = bin(line, "+", var(line, &start), var(line, &a.count));
        yes.push(scalar(line, a.end.clone(), next));
        yes.push(cursor(line, f, var(line, &a.end)));
        let owner = Owner {
            name: a.name.clone(), pool: f.storage.clone().unwrap(), start: var(line, &start),
            end: a.end.clone(), length: Some(n), mutable: false, relocatable: false, window: false,
        };
        yes.push(owner.binding(line));
        Ok((owner, fits))
    }

    pub(super) fn window(&self, a: &Allocation, args: (Expr, Expr), out: &mut Vec<Stmt>, yes: &mut Vec<Stmt>) -> Res<(Owner, Expr)> {
        let line = a.line;
        let f = self.records.arena(&a.pool).ok_or_else(|| format!("line {line}: buffer(offset, length, capacity) needs an arena"))?;
        let pool = f.storage.as_ref().unwrap();
        if self.owners.iter().any(|o| &o.pool == pool) {
            return Err(format!("line {line}: cannot borrow a buffer from {} with live allocations", a.pool));
        }
        let (base, length) = args;
        self.scalar_value(line, &base)?;
        self.scalar_value(line, &length)?;
        let start = format!("{}_base", a.scratch);
        let n = format!("{}_length", a.scratch);
        out.push(scalar(line, start.clone(), base));
        out.push(scalar(line, n.clone(), length));
        out.push(scalar(line, a.count.clone(), a.request.clone()));
        let offset = var(line, &start);
        let cap = var(line, &a.count);
        let limit = f.word(line, 1, false);
        let fits = bin(line, "<=", var(line, &n), cap.clone());
        let begins = bin(line, "<=", offset.clone(), limit.clone());
        let ends = bin(line, "<=", cap.clone(), bin(line, "-", limit, offset.clone()));
        let valid = bin(line, "&&", fits, bin(line, "&&", begins, ends));
        yes.push(scalar(line, a.end.clone(), bin(line, "+", offset.clone(), cap)));
        let owner = Owner {
            name: a.name.clone(), pool: pool.clone(), start: offset,
            end: a.end.clone(), length: Some(n), mutable: false, relocatable: false, window: true,
        };
        yes.push(owner.binding(line));
        Ok((owner, valid))
    }

    pub(super) fn pop_arena(&mut self, line: u32, arena: &str, name: &str, out: &mut Vec<Stmt>) -> Res<()> {
        let f = self.records.arena(arena).unwrap().clone();
        let store = f.storage.as_ref().unwrap();
        self.access(line, name)?;
        if self.owners.iter().any(|o| o.name == name && o.window) {
            return Err(format!("line {line}: cannot free a borrowed arena buffer"));
        }
        if !self.owners.iter().any(|o| o.pool == *store && o.name == name) {
            return Err(format!("line {line}: {name} was not allocated by {arena}"));
        }
        if !self.owners.iter().any(|o| o.pool == *store && o.relocatable)
            && self.owners.iter().rev().find(|o| o.pool == *store).is_none_or(|o| o.name != name) {
            return Err(format!("line {line}: free the last allocation of {arena} first"));
        }
        let (_, old) = self.consume(line, name, Some(store), out)?;
        self.tops.remove(store);
        let last = bin(line, "==", var(line, &old.end), f.word(line, 1, false));
        out.push(Stmt { line, kind: StmtKind::Assert(last) });
        for o in self.owners.iter().filter(|o| &o.pool == store) {
            let live = bin(line, "<=", var(line, &o.end), old.start.clone());
            out.push(Stmt { line, kind: StmtKind::Assert(live) });
        }
        out.push(cursor(line, &f, old.start));
        Ok(())
    }
}

#[derive(Clone)]
pub(super) struct Mark {
    pool: String,
    earlier: Vec<String>,
    parents: BTreeSet<String>,
}

impl State {
    fn allocations(&self, storage: &str) -> Vec<String> {
        self.owners.iter().filter(|o| o.pool == storage).map(|o| o.end.clone()).collect()
    }

    pub(super) fn mark_arena(&mut self, line: u32, pool: String, name: String, out: &mut Vec<Stmt>) -> Res<()> {
        if self.bound.contains(&name) {
            return Err(format!("line {line}: an arena mark needs a new name"));
        }
        self.bind(line, &name, None)?;
        let f = self.records.arena(&pool).ok_or_else(|| format!("line {line}: {pool} is not an arena"))?;
        let earlier = self.allocations(f.storage.as_ref().unwrap());
        let parents = self.marks.iter().filter(|(_, m)| m.pool == pool).map(|(x, _)| x.clone()).collect();
        out.push(scalar(line, name.clone(), f.word(line, 1, false)));
        self.marks.insert(name, Mark { pool, earlier, parents });
        Ok(())
    }

    pub(super) fn reset_arena(&mut self, line: u32, pool: String, name: String, out: &mut Vec<Stmt>) -> Res<()> {
        let f = self.records.arena(&pool).ok_or_else(|| format!("line {line}: {pool} is not an arena"))?;
        let mark = self.marks.get(&name).filter(|m| m.pool == pool)
            .ok_or_else(|| format!("line {line}: {name} is not a live mark of {pool}"))?;
        if mark.earlier != self.allocations(f.storage.as_ref().unwrap()) {
            return Err(format!("line {line}: reset {name} requires the allocations live at the mark"));
        }
        let limit = var(line, &name);
        let fits = bin(line, "<=", limit.clone(), f.word(line, 1, false));
        out.push(Stmt { line, kind: StmtKind::Assert(fits) });
        for end in &mark.earlier {
            let live = bin(line, "<=", var(line, end), limit.clone());
            out.push(Stmt { line, kind: StmtKind::Assert(live) });
        }
        self.tops.remove(f.storage.as_ref().unwrap());
        out.push(cursor(line, f, limit));
        self.marks.retain(|x, m| {
            if x == &name || m.parents.contains(&name) {
                self.spent.insert(x.clone(), "reset");
                false
            } else {
                true
            }
        });
        Ok(())
    }

    pub(super) fn check_arena_calls(&self, e: &Expr) -> Res<()> {
        for f in self.records.values.iter().flat_map(|r| &r.fields).filter(|f| f.arena()) {
            let storage = f.storage.as_ref().unwrap();
            if let Some(o) = self.owners.iter().find(|o| &o.pool == storage) {
                let full = |x: &Expr| matches!(&x.kind, ExprKind::Var(name) if name == storage);
                if full(e) || !crate::value::walk(e, &mut |p| {
                    !matches!(&p.kind, ExprKind::Call(_, args) if args.iter().any(full))
                }) {
                    return Err(format!("line {}: cannot lend {} with live allocation {}", e.line, f.path, o.name));
                }
            }
        }
        Ok(())
    }
}

impl State {
    pub(super) fn grow_arena(
        &self,
        arena: &str,
        a: &Allocation,
        old: &Owner,
        elem: &str,
        out: &mut Vec<Stmt>,
    ) -> Res<(Expr, Vec<Stmt>)> {
        let line = a.line;
        let f = self.records.arena(arena).ok_or_else(|| format!("line {line}: {arena} is not an arena"))?;
        if f.storage.as_ref() != Some(&old.pool) {
            return Err(format!("line {line}: {} was not allocated by {arena}", old.name));
        }
        let ExprKind::Var(point) = &old.start.kind else {
            return Err(format!("line {line}: expected an arena allocation"));
        };
        if !old.relocatable {
            return Err(format!("line {line}: cannot grow a fixed buffer"));
        }
        let top = self.tops.get(&old.pool) == Some(&old.name);
        let at_end = bin(line, "==", var(line, &old.end), f.word(line, 1, false));
        let put = |slot: &str, value| Stmt { line, kind: StmtKind::Assign(slot.into(), value) };
        out.push(scalar(line, a.count.clone(), a.request.clone()));
        let start = if top {
            out.push(Stmt { line, kind: StmtKind::Assert(at_end) });
            old.start.clone()
        } else {
            let loc = format!("{}_location", a.scratch);
            out.push(Stmt { line, kind: StmtKind::Let(true, loc.clone(), Some("usize".into()), f.word(line, 1, false)) });
            out.push(Stmt { line, kind: StmtKind::If(at_end, vec![put(&loc, old.start.clone())], vec![]) });
            let snapshot = format!("{}_base", a.scratch);
            out.push(scalar(line, snapshot.clone(), var(line, &loc)));
            var(line, &snapshot)
        };
        let count = var(line, &a.count);
        let available = bin(line, "-", f.word(line, 2, false), start.clone());
        let fits = bin(line, "<=", count.clone(), available);
        let capacity = old.capacity(line);
        let fits = if top { fits } else {
            bin(line, "||", bin(line, "<=", count.clone(), capacity.clone()), fits)
        };
        let next = bin(line, "+", start.clone(), count.clone());
        let args = vec![var(line, &old.name), var(line, &old.pool), start.clone(), var(line, &a.end)];
        let mut grow = vec![
            scalar(line, a.end.clone(), next),
            Stmt { line, kind: StmtKind::Call("#reserve".into(), args) },
        ];
        if !top {
            grow.extend(placement::transfer(a, old, &start, elem, true));
            grow.push(put(point, start));
        }
        grow.push(put(&old.end, var(line, &a.end)));
        grow.push(cursor(line, f, var(line, &a.end)));
        let update = StmtKind::Call("#update".into(), vec![var(line, &old.name)]);
        let more = bin(line, "<", capacity, count);
        Ok((fits, vec![Stmt { line, kind: update }, Stmt { line, kind: StmtKind::If(more, grow, vec![]) }]))
    }
}

impl State {
    pub(super) fn producer(&self) -> Option<&Field> {
        let (store, pool) = self.give.as_ref()?;
        self.records.arena(pool).filter(|f| f.storage.as_ref() == Some(store))
    }

    pub(super) fn send(&self, line: u32, f: &Field, e: &Expr, out: &mut Vec<Stmt>) -> Res<()> {
        let ExprKind::Var(name) = &e.kind else {
            return Err(format!("line {line}: return an allocation or use return; for failure"));
        };
        self.access(line, name)?;
        let Some(owner) = self.owners.iter().find(|o| &o.name == name && f.storage.as_ref() == Some(&o.pool)) else {
            return Err(format!("line {line}: {name} was not allocated by {}", f.path));
        };
        self.transferable(line, name)?;
        if owner.window {
            return Err(format!("line {line}: cannot return a borrowed arena buffer"));
        }
        self.no_children(line, name)?;
        let used = owner.length.as_ref().ok_or_else(|| format!("line {line}: {name} is not a buffer"))?;
        let start = bin(line, "==", owner.start.clone(), var(line, "pel__entry_cursor"));
        let end = bin(line, "==", var(line, &owner.end), f.word(line, 1, false));
        out.push(Stmt { line, kind: StmtKind::Assert(start) });
        out.push(Stmt { line, kind: StmtKind::Assert(end) });
        let fits = bin(line, "<", var(line, used), Expr { line, kind: ExprKind::Num(u64::MAX.into()) });
        out.push(Stmt { line, kind: StmtKind::Assert(fits) });
        out.push(Stmt { line, kind: StmtKind::Return(bin(line, "+", var(line, used), num(line, 1))) });
        Ok(())
    }

    pub(super) fn receive(&self, a: &Allocation, at: usize, out: &mut Vec<Stmt>, yes: &mut Vec<Stmt>) -> Res<(Owner, Expr)> {
        let line = a.line;
        let f = self.records.arena(&a.pool).ok_or_else(|| format!("line {line}: {} is not an arena", a.pool))?;
        let ExprKind::Call(_, args) = &a.request.kind else {
            return Err(format!("line {line}: expected an allocation call"));
        };
        let store = f.storage.as_ref().unwrap();
        let pos = args.windows(2).position(|pair| {
            matches!((&pair[0].kind, &pair[1].kind), (ExprKind::Var(x), ExprKind::Var(y)) if x == &f.header && y == store)
        }).ok_or_else(|| format!("line {line}: missing storage for {}", a.pool))?;
        for arg in args[..pos].iter().chain(&args[pos + 2..]) {
            self.check(arg)?;
        }
        let tag = super::super::own::pass_local(Pass::Receive, pos, &a.pool, at);
        let start = format!("{}_base", a.scratch);
        out.push(scalar(line, start.clone(), f.word(line, 1, false)));
        out.push(scalar(line, tag.clone(), a.request.clone()));
        let fits = bin(line, "<", num(line, 0), var(line, &tag));
        yes.push(scalar(line, a.count.clone(), bin(line, "-", var(line, &tag), num(line, 1))));
        yes.push(scalar(line, a.end.clone(), f.word(line, 1, false)));
        let owner = Owner {
            name: a.name.clone(),
            pool: store.clone(),
            start: var(line, &start),
            end: a.end.clone(),
            length: Some(a.count.clone()),
            mutable: false,
            relocatable: false,
            window: false,
        };
        yes.push(owner.binding(line));
        Ok((owner, fits))
    }
}

#[cfg(test)]
mod tests {
    use super::super::super::{parse, FnDef, Item};
    use super::*;

    fn function(text: &str) -> Res<FnDef> {
        let mut items = parse(&format!("pub fn main{text}"))?;
        let Item::Fn(f) = items.pop().unwrap() else { panic!() };
        Ok(f)
    }

    fn body(text: &str) -> Res<FnDef> {
        function(&format!("(a: &mut arena [u8], z: &mut arena [u8]) -> (r: usize) {{ {text} }}"))
    }

    fn reject(code: &str, reason: &str) {
        let err = body(code).err().unwrap_or_else(|| panic!("accepted {code}"));
        assert!(err.contains(reason), "{code}: {err}");
    }

    #[test]
    fn borrowed_windows_survive_moves_and_changes_of_length() -> Res<()> {
        for inner in [
            "a.free(b);",
            "let c = move b; a.free(c);",
            "with c = b.push(1) { a.free(c); } else {}",
            "with c = b.truncate(0) { a.free(c); } else {}",
            "if a.try_reserve(&mut own b, 4) { a.free(b); }",
            "if a.try_reserve(&mut own b, 4) { let c = move b; a.free(c); }",
            "if a.try_reserve(&mut own b, 4) { with c = b.push(1) { a.free(c); return 0; } else { return 0; } }",
            "if a.try_reserve(&mut own b, 4) { with c = b.truncate(0) { a.free(c); return 0; } else { return 0; } }",
        ] {
            reject(&format!("with mut b = a.buffer(0, 1, 2) {{ {inner} }} else {{}} return 0;"),
                   "cannot free a borrowed arena buffer");
        }
        for inner in [
            "return b;",
            "let c = move b; return c;",
            "if a.try_reserve(&mut own b, 4) { let c = move b; return c; } return;",
        ] {
            let bad = function(&format!("(a: &mut arena [u64]) -> (out: own a) {{
                with mut b = a.buffer(0, 1, 2) {{ {inner} }} else {{ return; }}
            }}"));
            assert!(bad.unwrap_err().contains("cannot return a borrowed arena buffer"), "{inner}");
        }
        reject("with b = a.alloc(0, 3) { with c = a.buffer(0, 0, 1) {} else {} } else {}",
               "with live allocations");
        reject("with b = a.buffer(0, 0, 3) { with c = a.buffer(0, 0, 1) {} else {} } else {}",
               "with live allocations");
        body("with mut b = a.buffer(0, 1, 2) { if a.try_reserve(&mut own b, 4) { let c = move b; return c.capacity(); } return b.len(); } else { return 0; }")?;
        body("with mut b = a.buffer(0, 1, 2) { with c = a.alloc(0, 1) { a.free(c); } else {} return b.len(); } else { return 0; }")?;
        Ok(())
    }

    #[test]
    fn arena_frame_and_allocation_result() -> Res<()> {
        let f = function("(a: &mut arena [u64], n: usize) -> (out: own a)
            ensures out.is_some() ==> out.capacity() == n,
                    forall i in 0..out.len(): out[i] == 0
            { with b = a.alloc(0, n) { return b; } else { return; } }")?;
        assert_eq!(f.params[0].0, "pel__record_3_0_11_PelArenaU64_w_7_storage");
        assert_eq!(f.params[1].0, "pel__field_0_0_storage");
        assert_eq!(f.result.unwrap().0, format!("pel__allocated_{}", f.params[0].0));
        assert_eq!(f.requires.len(), 3);
        assert_eq!(f.ensures.len(), 9);
        let caller = body("with x = allocate(&mut a, 5) { let b = move x; a.free(b); return 1; } else { return 0; }")?;
        let receives = caller.body.unwrap().into_iter().filter_map(|s| match s.kind {
            StmtKind::Let(_, x, _, _) => super::super::super::own::passed(&x).map(|(p, k, name)| (p, k, name.to_string())),
            _ => None,
        }).collect::<Vec<_>>();
        assert_eq!(receives, [(Pass::Receive, 0, "a".into())]);
        Ok(())
    }

    #[test]
    fn allocation_roundtrip_preserves_the_actual_arena_position() -> Res<()> {
        let f = function("(n: usize, a: &mut arena [u8]) -> (out: own a)
            ensures out.len() - 1 < out.len() ==> out[out.len() - 1] == 5
            { with b = a.alloc(n, n) { return b; } else { return; } }")?;
        assert!(!f.ensures.iter().any(|e| super::super::super::own::mentions_owner(e, "out")));
        let caller = body("with x = allocate(4, &mut a) { a.free(x); return 1; } else { return 0; }")?;
        assert!(caller.body.unwrap().iter().any(|s| match &s.kind {
            StmtKind::Let(_, x, _, _) => super::super::super::own::passed(x) == Some((Pass::Receive, 1, "a")),
            _ => false,
        }));
        for name in ["pel__receive_0_a_1", "pel__allocated_a", "pel__entry_cursor", "pel__outside"] {
            reject(&format!("let {name} = 1; return {name};"), "reserved for ownership");
        }
        Ok(())
    }

    #[test]
    fn local_arena_releases_the_parent_and_limits_its_lifetime() -> Res<()> {
        let scoped = |inner: &str, exit: &str| {
            function(&format!("(data: &mut [u64]) -> (r: usize) {{
                with mut a = data.arena(0) {{ {inner} }} else {{ return data.len(); }}
                {exit}
            }}"))
        };
        scoped("with b = a.alloc(0, 1) { a.free(b); } else {}", "return data.len();")?;
        for inner in ["let n = data.len();", "data[0] = 0;", "with mut b = data.arena(0) {} else {}"] {
            let err = scoped(inner, "return 0;").err().expect("access to borrowed storage");
            assert!(err.contains("lent to an arena"), "{err}");
        }
        assert!(scoped("let m = a.mark();", "a.reset(m); return 0;").is_err());
        Ok(())
    }

    #[test]
    fn allocation_provenance_and_lifetime() {
        for (code, reason) in [
            ("z.free(b);", "not allocated by z"),
            ("a.free(b); a.free(b);", "was freed"),
            ("a.free(b); return b.len();", "was freed"),
            ("let q = move b; return b.len();", "was moved"),
            ("if b.try_reserve(8) {} else {}", "use a.try_reserve"),
            ("if z.try_reserve(&mut own b, 8) {} else {}", "not allocated by z"),
            ("return pass(&mut a);", "cannot lend"),
            ("let n = pass(&mut a);", "cannot lend"),
            ("with c = a.alloc(0, pass(&mut a)) {} else {}", "cannot lend"),
        ] {
            reject(&format!("with mut b = a.alloc(0, 3) {{ {code} }} else {{ return 0; }}"), reason);
        }
        reject("with b = a.alloc(1, 1) { with c = a.alloc(1, 1) { a.free(b); } else {} } else {}", "free the last allocation");
        reject("return a[0];", "through an allocation");
        reject("let x = move a;", "cannot move an arena");
        reject("with b = a.alloc(3) {} else {}", "alloc(length, capacity)");
        assert!(parse("struct PelArenaU8 { storage: own [u8] }").is_err());
        assert!(function("(a: &mut arena [u8], z: &mut arena [u8]) -> (out: own a)
            { with b = z.alloc(0, 2) { return b; } else { return; } }").is_err());
    }

    #[test]
    fn marks_are_local_consumed_and_ordered() -> Res<()> {
        body("let m = a.mark(); with b = a.alloc(0, 1) { a.free(b); } else {} a.reset(m); return 1;")?;
        body("let m = a.mark(); let inner = a.mark(); let other = z.mark(); a.reset(inner); a.reset(m); z.reset(other); return 1;")?;
        for (code, reason) in [
            ("z.reset(m);", "not a live mark"),
            ("return m;", "arena mark"),
            ("a.reset(m); a.reset(m);", "not a live mark"),
            ("let n = a.mark(); a.reset(m); a.reset(n);", "not a live mark"),
            ("with b = a.alloc(0, 1) { a.reset(m); } else {}", "allocations live"),
            ("if a.len() == 0 { a.reset(m); } else {}", "inconsistent use"),
        ] {
            reject(&format!("let m = a.mark(); {code}"), reason);
        }
        Ok(())
    }
}
