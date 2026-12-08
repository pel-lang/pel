use crate::derive::rhs;
use crate::syntax::{strip_app, term, Parser};
use crate::tactic::Context;
use crate::Res;
use pel_hol::term::{Kind, Term};
use std::io::{BufRead, Write};
use std::rc::Rc;
use pel_hol::compute::Code;

const INPUTS: usize = 111;
const OUTPUTS: usize = 101;

fn flat(t: &Term, out: &mut Vec<u128>) -> Res<()> {
    if let Some(n) = pel_hol::compute::numeral(t)? {
        out.push(n);
        return Ok(());
    }
    let (h, args) = strip_app(t);
    let Kind::Const(n) = h.kind() else { return Err("vectors: the value is not closed".into()) };
    match &**n {
        "T" => out.push(1),
        "F" => out.push(0),
        _ => {
            for a in args.iter() {
                flat(a, out)?;
            }
        }
    }
    Ok(())
}

fn goal(head: &Term, v: &[u128]) -> Res<Term> {
    let (t, f) = (term("T")?, term("F")?);
    let mut g = head.clone();
    for (i, x) in v.iter().enumerate() {
        let a = match i {
            1 | 2 | 109 | 110 => if *x == 0 { f.clone() } else { t.clone() },
            _ => crate::arith::mk_numeral(*x)?,
        };
        g = Term::app(&g, &a)?;
    }
    Ok(g)
}

fn value(head: &Term, v: &[u128], code: &mut Option<Rc<Code>>, names: &[String], eqs: &[pel_hol::thm::Thm]) -> Res<Option<Vec<u128>>> {
    let g = goal(head, v)?;
    if code.is_none() {
        *code = Some(crate::compute::code(&g, names, eqs)?);
    }
    let th = crate::compute::eval(code.as_ref().unwrap(), &g)?;
    let mut out = vec![];
    flat(&rhs(&th)?, &mut out)?;
    match out.len() {
        0 => Ok(None),
        OUTPUTS => Ok(Some(out)),
        n => Err(format!("vectors: a value with {n} numbers")),
    }
}

fn base(v: &[u128]) -> Vec<u128> {
    let mut o: Vec<u128> = v[12..76].to_vec();
    o.extend_from_slice(&[v[1], v[2], v[3]]);
    o.extend_from_slice(&v[77..111]);
    o
}

fn string(p: &mut Parser) -> Res<String> {
    match p.peek() {
        Some(crate::syntax::Tok::Str(s)) => {
            let s = s.clone();
            p.pos += 1;
            Ok(s)
        }
        _ => Err("vectors: expected a file name".into()),
    }
}

fn num(p: &mut Parser) -> Res<u128> {
    let w = p.id()?;
    w.parse::<u128>().map_err(|_| format!("vectors: not a number {w}"))
}

pub fn command(ctx: &Context, p: &mut Parser) -> Res<()> {
    let name = p.id()?;
    let head = term(&p.id()?)?;
    p.need("[")?;
    let mut names = vec![];
    while !p.eat("]") {
        names.push(p.id()?);
        p.eat(",");
    }
    let eqs = names.iter().map(|n| ctx.thms.get(n).cloned().ok_or_else(|| format!("unknown theorem {n}"))).collect::<Res<Vec<_>>>()?;
    let start = std::time::Instant::now();
    let mut code = None;
    if let Some(crate::syntax::Tok::Str(_)) = p.peek() {
        let src = string(p)?;
        let dst = string(p)?;
        p.need(";")?;
        let f = std::io::BufReader::new(std::fs::File::open(&src).map_err(|e| format!("{src}: {e}"))?);
        let mut o = std::io::BufWriter::new(std::fs::File::create(&dst).map_err(|e| format!("{dst}: {e}"))?);
        let mut n = 0;
        for line in f.lines() {
            let line = line.map_err(|e| e.to_string())?;
            let mut it = line.split_whitespace();
            let Some(id) = it.next() else { continue };
            let v: Vec<u128> = it.map(|x| x.parse::<u128>().map_err(|_| format!("vectors: bad number {x}"))).collect::<Res<_>>()?;
            if v.len() != INPUTS {
                return Err(format!("vectors: {id} has {} inputs", v.len()));
            }
            let text = match value(&head, &v, &mut code, &names, &eqs) {
                Ok(None) => "U".to_string(),
                Ok(Some(out)) => out.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(" "),
                Err(e) => format!("E {e}"),
            };
            writeln!(o, "{id} {text}").map_err(|e| e.to_string())?;
            n += 1;
        }
        println!("vectors {name}: {n} cases in {:.1}s", start.elapsed().as_secs_f64());
        return Ok(());
    }
    let (mut n, mut bad) = (0, vec![]);
    while !p.eat("end") {
        let mut v = vec![];
        while !p.at("=") {
            v.push(num(p)?);
        }
        p.need("=")?;
        if v.len() != INPUTS {
            return Err(format!("vectors: case {n} has {} inputs", v.len()));
        }
        let want = if p.eat("U") {
            None
        } else {
            let mut o = base(&v);
            while !p.at(";") {
                let k = num(p)? as usize;
                p.need(":")?;
                let x = num(p)?;
                *o.get_mut(k).ok_or("vectors: index out of range")? = x;
            }
            Some(o)
        };
        p.need(";")?;
        let got = value(&head, &v, &mut code, &names, &eqs).map_err(|e| format!("case {n}: {e}"))?;
        if got != want {
            bad.push(n);
        }
        n += 1;
    }
    println!("vectors {name}: {n} cases, {} differ, {:.1}s", bad.len(), start.elapsed().as_secs_f64());
    if !bad.is_empty() {
        return Err(format!("vectors {name}: cases {:?} differ", &bad[..bad.len().min(20)]));
    }
    Ok(())
}
