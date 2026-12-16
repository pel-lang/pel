use super::{truth, Env, V};
use crate::syntax::{FnDef, Type};
use std::collections::HashMap;

const DATA: u64 = 4096;
const STACK: usize = 4096;
const STRIDE: usize = 128;
const INPUT: usize = 4 * STRIDE;
const TOP: u64 = DATA + (INPUT + STACK) as u64;
const CODE: u64 = 65536;
const EXIT: u64 = CODE - 4;

struct Memory {
    bytes: [u8; INPUT + STACK],
    live: [u8; INPUT + STACK],
}

impl Memory {
    fn span(&self, addr: u64, n: usize, permission: u8) -> Option<std::ops::Range<usize>> {
        let start = usize::try_from(addr.checked_sub(DATA)?).ok()?;
        let range = start..start.checked_add(n)?;
        self.live.get(range.clone())?.iter().all(|&p| p >= permission).then_some(range)
    }

    fn load(&self, addr: u64, n: usize) -> Option<u64> {
        let mut value = [0; 8];
        value[..n].copy_from_slice(&self.bytes[self.span(addr, n, 1)?]);
        Some(u64::from_le_bytes(value))
    }

    fn store(&mut self, addr: u64, n: usize, value: u64) -> Option<()> {
        let range = self.span(addr, n, 2)?;
        self.bytes[range].copy_from_slice(&value.to_le_bytes()[..n]);
        Some(())
    }
}

struct Ins<'a> {
    op: &'a str,
    args: [u64; 3],
}

impl<'a> Ins<'a> {
    fn parse(text: &'a str) -> Option<Self> {
        crate::opt::image::encode(text)?;
        let mut fields = text.split_ascii_whitespace();
        let op = fields.next()?;
        let mut args = [0; 3];
        for (slot, field) in fields.enumerate() {
            *args.get_mut(slot)? = field.parse().ok()?;
        }
        Some(Self { op, args })
    }
}

fn execute(code: &[Ins], start: usize, mut r: [u64; 32], h: &mut Memory, fuel: &mut usize) -> Option<u64> {
    r[30] = EXIT;
    r[31] = TOP;
    let (mut pc, mut eq, mut lo) = (CODE, false, false);
    let mut frame = TOP;
    let mut called = false;
    let mut saved = None;
    while pc != EXIT {
        *fuel = fuel.checked_sub(1)?;
        let offset = pc.checked_sub(CODE)?;
        if offset % 4 != 0 {
            return None;
        }
        let index = usize::try_from(offset / 4).ok()?;
        if (index >= start) != saved.is_some() {
            return None;
        }
        let ins = code.get(index)?;
        let [a, b, c] = ins.args;
        let (d, n, m) = (a as usize, b as usize, c as usize);
        let mut next = pc + 4;
        match ins.op {
            "Movz" => r[d] = b,
            "Mov" => r[d] = r[n],
            "Add" => r[d] = r[n].wrapping_add(r[m]),
            "Sub" => r[d] = r[n].wrapping_sub(r[m]),
            "Mul" => r[d] = r[n].wrapping_mul(r[m]),
            "Addi" => r[d] = r[n].wrapping_add(c),
            "Subi" => r[d] = r[n].wrapping_sub(c),
            "Cmp" => (eq, lo) = (r[d] == r[n], r[d] < r[n]),
            "CsetEq" => r[d] = eq as u64,
            "CsetLo" => r[d] = lo as u64,
            "Ldrb" => r[d] = h.load(r[n].wrapping_add(r[m]), 1)?,
            "Strb" => h.store(r[n].wrapping_add(r[m]), 1, r[d])?,
            "Ldrq" => r[d] = h.load(r[n].checked_add(8u64.checked_mul(r[m])?)?, 8)?,
            "Strq" => h.store(r[n].checked_add(8u64.checked_mul(r[m])?)?, 8, r[d])?,
            "Subsp" => {
                let sp = r[31].checked_sub(a)?;
                if sp < TOP - STACK as u64 {
                    return None;
                }
                h.live[(sp - DATA) as usize..(r[31] - DATA) as usize].fill(2);
                r[31] = sp;
            }
            "Addsp" => {
                let sp = r[31].checked_add(a)?;
                if sp > frame {
                    return None;
                }
                h.live[(r[31] - DATA) as usize..(sp - DATA) as usize].fill(0);
                r[31] = sp;
            }
            "Spadd" => r[d] = r[31].checked_add(b)?,
            "Ldrx" => r[d] = h.load(r[31].checked_add(b)?, 8)?,
            "Strx" => h.store(r[31].checked_add(b)?, 8, r[d])?,
            "Adr" => r[d] = pc.wrapping_add(b),
            "Blr" => {
                if saved.is_some() || r[d] != CODE + start as u64 * 4 {
                    return None;
                }
                frame = r[31];
                h.live[(frame - DATA) as usize..].fill(0);
                saved = Some(next);
                next = r[d];
                r[30] = pc + 4;
                called = true;
            }
            "Ret" => {
                next = saved.take().unwrap_or(EXIT);
                if r[30] != next || r[31] != frame {
                    return None;
                }
                h.live[(frame - DATA) as usize..].fill(2);
                frame = TOP;
            }
            "Cbz" => {
                if r[d] == 0 {
                    next = pc.wrapping_add(b);
                }
            }
            "Branch" | "Bne" | "Blo" | "Bhs" => {
                let branch = match ins.op {
                    "Bne" => !eq,
                    "Blo" => lo,
                    "Bhs" => !lo,
                    _ => true,
                };
                if branch {
                    next = pc.wrapping_add(a);
                }
            }
            _ => return None,
        }
        if r[31] % 16 != 0 || (next == EXIT && ins.op != "Ret") {
            return None;
        }
        pc = next;
    }
    (called && saved.is_none() && r[31] == TOP).then_some(r[0])
}

fn sample(f: &FnDef, code: &[Ins], start: usize, values: &[usize], fuel: &mut usize) -> Option<String> {
    let (result, Type::Name(ty, None)) = f.result.as_ref()? else { return None };
    if !matches!(ty.as_str(), "usize" | "u64" | "u32" | "u16" | "u8") {
        return None;
    }
    let specs = HashMap::new();
    let mut env = Env { vars: HashMap::new(), old: HashMap::new(), specs: &specs, depth: 0, fuel: Some(1024) };
    let mut r = [0; 32];
    let mut reg = 0;
    let mut arrays = vec![];
    let mut h = Memory { bytes: [0; INPUT + STACK], live: [0; INPUT + STACK] };
    for ((name, ty), &k) in f.params.iter().zip(values) {
        let value = match ty {
            Type::Name(t, None) if matches!(t.as_str(), "usize" | "u64" | "u32" | "u16" | "u8") => {
                r[reg] = k as u64;
                reg += 1;
                V::N(k as i128)
            }
            Type::Slice(write, t, _) if t == "u8" || t == "u64" => {
                let w = if t == "u8" { 1 } else { 8 };
                let base = arrays.len() * STRIDE;
                let ptr = DATA + base as u64;
                let mut xs = Vec::with_capacity(k);
                h.live[base..base + k * w].fill(2);
                for i in 0..k {
                    let x = (i + 1 + arrays.len() * 32) as u64;
                    h.store(ptr + (i * w) as u64, w, x)?;
                    xs.push(x as i128);
                }
                if !write {
                    h.live[base..base + k * w].fill(1);
                }
                arrays.push((name, ptr, w, k));
                r[reg] = ptr;
                r[reg + 1] = k as u64;
                reg += 2;
                V::S(xs)
            }
            _ => return None,
        };
        env.vars.insert(name.clone(), value);
    }
    env.old = env.vars.clone();
    for clause in &f.requires {
        if !truth(env.eval(clause).ok()?).ok()? {
            return None;
        }
    }
    let got = execute(code, start, r, &mut h, fuel)?;
    env.vars.insert(result.clone(), V::N(got as i128));
    for (name, ptr, w, len) in arrays {
        let xs = (0..len).map(|j| h.load(ptr + (j * w) as u64, w).map(i128::from)).collect::<Option<Vec<_>>>()?;
        env.vars.insert(name.clone(), V::S(xs));
    }
    let show = |x: &V| match x {
        V::S(v) => format!("{v:?}"),
        V::N(n) => n.to_string(),
        _ => unreachable!(),
    };
    for clause in &f.ensures {
        if !truth(env.eval(clause).ok()?).ok()? {
            let mut inputs = vec![];
            let mut outputs = vec![format!("{result} = {got}")];
            for (name, _) in &f.params {
                let old = env.old.get(name)?;
                let new = env.vars.get(name)?;
                inputs.push(format!("{name} = {}", show(old)));
                if new != old {
                    outputs.push(format!("{name} = {}", show(new)));
                }
            }
            return Some(format!("sep: the postcondition does not follow at the return (line {}, ARM64 example: {} -> {})",
                clause.line, inputs.join(", "), outputs.join(", ")));
        }
    }
    None
}

pub(crate) fn search(f: &FnDef, caller: &[String], callee: &[String]) -> Option<String> {
    if f.params.len() > 4 || f.ensures.is_empty() || f.signed_abi.is_some() || !f.free.is_empty()
        || !f.params.iter().any(|(_, t)| matches!(t, Type::Slice(true, _, _)))
        || caller.len() + callee.len() > 2048 || callee.is_empty() {
        return None;
    }
    let code = caller.iter().chain(callee).map(|x| Ins::parse(x)).collect::<Option<Vec<_>>>()?;
    let mut fuel = 32768;
    for i in 0..5usize.pow(f.params.len() as u32).min(128) {
        let mut row = [0; 4];
        let mut n = i;
        for k in &mut row[..f.params.len()] {
            *k = n % 5;
            n /= 5;
        }
        if fuel == 0 {
            break;
        }
        if let Some(failure) = sample(f, &code, caller.len(), &row, &mut fuel) {
            return Some(failure);
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::syntax::{self, Item};

    fn procedure(ty: &str, pre: &str, post: &str) -> FnDef {
        let src = format!("pub fn check(x: &mut [{ty}], n: usize) -> (r: usize) requires {pre} ensures {post} {{ return n; }}");
        let [Item::Fn(f)] = &syntax::parse(&src).unwrap()[..] else { panic!() };
        f.clone()
    }

    fn lines(text: &str) -> Vec<String> {
        text.split(',').map(str::to_string).collect()
    }

    fn caller() -> Vec<String> {
        lines("Subsp 16,Strx 30 0,Adr 9 20,Blr 9,Ldrx 30 0,Addsp 16,Ret")
    }

    #[test]
    fn changed_data_is_reported_only_under_the_precondition() {
        for (t, load, store) in [("u8", "Ldrb", "Strb"), ("u64", "Ldrq", "Strq")] {
            let f = procedure(t, "n < x.len()", "x == old(x)");
            let changed = lines(&format!("Movz 8 7,{store} 8 0 2,Mov 0 2,Ret"));
            let same = lines(&format!("{load} 8 0 2,{store} 8 0 2,Mov 0 2,Ret"));
            let failure = search(&f, &caller(), &changed).unwrap();
            assert!(failure.contains("x = [1], n = 0 -> r = 0, x = [7]"));
            assert!(search(&f, &caller(), &same).is_none());
            let excluded = procedure(t, "n == x.len()", "x == old(x)");
            assert!(search(&excluded, &caller(), &changed).is_none());
        }
    }

    #[test]
    fn partial_executions_never_make_examples() {
        let f = procedure("u8", "n < x.len()", "r == 42");
        for text in ["Branch 0", "Blr 0", "Ret,Unknown", "Ldrb 1 0 1,Ret", "Strx 0 8,Ret",
                     "Mov 30 1,Ret", "Addsp 16,Ret", "Mov 32 1,Ret", "Add 0 1,Ret", "Movz 0 65536,Ret"] {
            assert!(search(&f, &caller(), &lines(text)).is_none(), "{text}");
        }
        for wrong in ["Adr 9 20,Blr 9,Ret", "Branch 12,Blr 0,Ret", "Branch 18446744073709551612,Ret", "Ret"] {
            assert!(search(&f, &lines(wrong), &lines("Movz 0 0,Ret")).is_none(), "{wrong}");
        }
        assert!(search(&f, &caller(), &lines("Movz 0 10,Ret")).unwrap().contains("r = 10"));
    }

    #[test]
    fn bounded_loops_and_quantifiers_check_the_returned_memory() {
        let f = procedure("u8", "0 < x.len()", "forall j in 0..x.len(): x[j] == old(x)[j]");
        let callee = lines("Movz 8 0,Movz 9 1,Strb 9 0 8,Addi 8 8 1,Cmp 8 1,Blo 18446744073709551604,Mov 0 1,Ret");
        assert!(search(&f, &caller(), &callee).unwrap().contains("x = [1, 2], n = 0 -> r = 2, x = [1, 1]"));
        let long = procedure("u8", "0 < x.len()", "forall j in 0..90000: j < 89999");
        assert!(search(&long, &caller(), &callee).is_none());
    }
}
