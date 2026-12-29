use super::{
    declaration, head, obligation, parse, path, Builder, Condition, Definition, Expr, Function,
    Generated, Guard, Input, Line, Operation, Part, Scalar, Stmt, Token, Width, Word,
};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

const SCAN: &str = "expected a counted loop returning the first matching index or its upper bound";

pub(super) fn possible(lines: &[Line]) -> bool {
    matches!(lines, [Line(_, Stmt::For(..)), Line(_, Stmt::Return(_))])
}

struct Predicate<'a> {
    index: &'a str,
    reads: BTreeMap<&'a str, &'a str>,
}

impl Predicate<'_> {
    fn word(&self, e: &Expr, at: &str) -> Result<String, String> {
        Ok(match e {
            Expr::Name(name) if name == self.index => at.into(),
            Expr::Name(name) => match self.reads.get(name.as_str()) {
                Some(slice) => format!("{slice}[{at}]"),
                None => name.clone(),
            },
            Expr::Num(n) => n.to_string(),
            Expr::Variant(Width::Bool, bit @ 0..=1) => (*bit != 0).to_string(),
            Expr::Length(name) => format!("{name}.len()"),
            Expr::At(name, i, Part::Element) => format!("{name}[{}]", self.word(i, at)?),
            Expr::Matches(name, i, bytes) => {
                let bytes = bytes.iter().flat_map(|b| std::ascii::escape_default(*b));
                let text = String::from_utf8(bytes.collect()).unwrap();
                format!("{name}.matches_at({}, b\"{text}\")", self.word(i, at)?)
            }
            _ => return Err("expected a word, length or element in a scan condition".into()),
        })
    }

    fn guard(&self, g: &Guard, at: &str) -> Result<String, String> {
        Ok(match g {
            Guard::Test(_, Condition(a, op, b)) => format!(
                "{} {} {}",
                self.word(a, at)?,
                path::comparison(*op),
                self.word(b, at)?
            ),
            Guard::And(a, b) | Guard::Or(a, b) => {
                let sign = if matches!(g, Guard::And(..)) {
                    "&&"
                } else {
                    "||"
                };
                format!("({} {sign} {})", self.guard(a, at)?, self.guard(b, at)?)
            }
            Guard::Not(inner) => format!("!({})", self.guard(inner, at)?),
            Guard::Do(..) => return Err(SCAN.into()),
        })
    }

    fn outcomes(&self, g: &Guard, at: &str) -> Result<[Vec<String>; 2], String> {
        match g {
            Guard::Test(..) => {
                let c = self.guard(g, at)?;
                Ok([vec![format!("!({c})")], vec![c]])
            }
            Guard::Not(a) => {
                let [no, yes] = self.outcomes(a, at)?;
                Ok([yes, no])
            }
            Guard::And(a, b) | Guard::Or(a, b) => {
                let mut paths = self.outcomes(a, at)?;
                let next = usize::from(matches!(g, Guard::And(..)));
                let before = std::mem::take(&mut paths[next]);
                for (dest, rest) in paths.iter_mut().zip(self.outcomes(b, at)?) {
                    if dest.len() + before.len() * rest.len() > 64 {
                        return Err(super::LARGE.into());
                    }
                    for first in &before {
                        for last in &rest {
                            dest.push(format!("{first} && {last}"));
                        }
                    }
                }
                Ok(paths)
            }
            Guard::Do(..) => Err(SCAN.into()),
        }
    }

    fn requires(&self, g: &Guard, at: &str, expected: bool) -> Result<String, String> {
        fn distributes(g: &Guard, expected: bool, followed: bool) -> bool {
            match g {
                Guard::Not(a) => distributes(a, !expected, followed),
                Guard::And(a, b) | Guard::Or(a, b) => {
                    let split = matches!(g, Guard::And(..)) == expected;
                    split && followed
                        || distributes(a, expected, !split)
                        || distributes(b, expected, followed)
                }
                _ => false,
            }
        }
        if !distributes(g, expected, false) {
            let text = self.guard(g, at)?;
            return Ok(if expected { text } else { format!("!({text})") });
        }
        let paths = self.outcomes(g, at)?;
        Ok(paths[usize::from(!expected)]
            .iter()
            .map(|path| format!("!({path})"))
            .collect::<Vec<_>>()
            .join(" && "))
    }

    fn claim(&self, guard: &Guard, low: &Word, high: &Word) -> Result<String, String> {
        let mut text = format!("result <= {high}");
        if low != &Word::Number(0) {
            write!(
                text,
                ", {low} <= {high} ==> {low} <= result, {low} > {high} ==> result == {high}"
            )
            .unwrap();
        }
        let end = self.requires(guard, "result", true)?;
        let index = Word::Query;
        let turn = self.requires(guard, &index.to_string(), false)?;
        for slice in self.reads.values().copied().collect::<BTreeSet<_>>() {
            write!(
                text,
                ", result < {high} ==> result < {slice}.len(), forall {index} in {low}..result: {index} < {slice}.len()"
            )
            .unwrap();
        }
        write!(
            text,
            ", result < {high} ==> {end}, forall {index} in {low}..result: {turn}"
        )
        .unwrap();
        Ok(text)
    }
}

fn stop(index: &str, lines: &[Line]) -> Result<Guard, String> {
    let mut tests = lines.iter().map(|line| {
        let Line(_, Stmt::If(g, yes, no)) = line else {
            return Err(SCAN);
        };
        if !no.is_empty()
            || !matches!(yes.as_slice(), [Line(_, Stmt::Return(Expr::Name(name)))] if name == index)
        {
            return Err(SCAN);
        }
        Ok(g.clone())
    });
    let mut test = tests.next().ok_or(SCAN)??;
    for next in tests {
        test = Guard::Or(Box::new(test), Box::new(next?));
    }
    Ok(test)
}

pub(super) fn generate(
    src: &str,
    tokens: &[Token],
    prefix: &str,
    header: head::Head,
    function: Function,
) -> Result<Generated, String> {
    let [Line(_, Stmt::For(index, lo, hi, turn)), Line(_, Stmt::Return(miss))] =
        function.body.as_slice()
    else {
        return Err(SCAN.into());
    };
    if function.result != Width::Word
        || !function.others.is_empty()
        || header
            .given
            .iter()
            .flatten()
            .any(|(field, _)| !field.is_empty())
        || function
            .signature
            .scalars
            .iter()
            .any(|s| s.name.contains('.'))
        || hi != miss
        || !matches!(lo, Expr::Name(_) | Expr::Num(_) | Expr::Length(_))
        || !matches!(hi, Expr::Name(_) | Expr::Num(_) | Expr::Length(_))
    {
        return Err(SCAN.into());
    }
    let mut builder = Builder::default();
    let (params, mut scope) = builder.parameters(&function, &header, tokens)?;
    let mut operations = Vec::new();
    let low = builder.value(lo, &scope, &mut operations)?;
    let high = builder.value(hi, &scope, &mut operations)?;
    Scalar::Word.accepts(low.shape())?;
    Scalar::Word.accepts(high.shape())?;
    scope.locals.push((index, false, Word::Query, Scalar::Word));
    let mut predicate = Predicate {
        index,
        reads: BTreeMap::new(),
    };
    let mut lines = match turn.as_slice() {
        [Line(_, Stmt::Invariant(_)), rest @ ..] => rest,
        lines => lines,
    };
    while let [Line(line, Stmt::Let(name, e, false, None | Some(Width::Word))), rest @ ..] = lines {
        let Expr::At(slice, at, Part::Element) = e else {
            return Err(SCAN.into());
        };
        if !matches!(&**at, Expr::Name(i) if i == index)
            || name == index
            || predicate.reads.insert(name, slice).is_some()
        {
            return Err(SCAN.into());
        }
        operations.push(Operation::Line(*line));
        let read = builder.value(e, &scope, &mut operations)?;
        scope.locals.push((name, false, read, Scalar::Word));
        lines = rest;
    }
    if lines.len() > 32 {
        return Err(super::LARGE.into());
    }
    let mut guard = stop(index, lines)?;
    let claim = predicate.claim(&guard, &low, &high)?;
    crate::flow::expand_patterns(&mut guard);
    let yes = builder.finish(&scope, Word::Number(1), None, &mut operations)?;
    let no = builder.finish(&scope, Word::Number(0), None, &mut operations)?;
    let decision = builder.branch(&guard, &scope, yes, no)?;
    let body = builder.graph.checked(operations, decision)?;
    builder.graph.iteration = Some(path::Iteration::First(low, high));
    let executable = builder
        .graph
        .render(&params, &body, &[], &builder.packed, false, true);
    parse(&executable)?;
    let (offset, claim) = obligation(&header, tokens, &claim);
    let mut source = src.to_string();
    source.insert_str(offset, &claim);
    let start = tokens[header.own.start].2;
    let open = tokens[header.own.end].2 + claim.len();
    let interface = format!("{prefix}{};\n", &source[start..open]);
    let interface = super::super::scope::renamed(&interface)?.unwrap_or(interface);
    declaration(&interface)?;
    parse(&source)?;
    Ok(Generated {
        definition: Definition {
            source,
            interface,
            executable,
        },
        function,
        header,
        graph: builder.graph,
        helpers: builder.helpers,
        params,
        body,
    })
}

pub(super) fn wrapper(text: &mut String, params: &[Input], low: &Word, high: &Word) {
    let formal = params
        .iter()
        .map(Input::parameter)
        .collect::<Vec<_>>()
        .join(", ");
    let args = params
        .iter()
        .map(Input::to_string)
        .chain([Word::Query.to_string()])
        .collect::<Vec<_>>()
        .join(", ");
    let index = Word::Query;
    writeln!(
        text,
        "fn path_result({formal}) -> PathResult {{
    for {index} in {low}..{high} {{
        let path_word_turn = path_word_test({args});
        if !path_word_turn.ok {{ return path_word_turn; }}
        if path_word_turn.value != 0 {{
            return PathResult {{ ok: true, value: {index} }};
        }}
    }}
    return PathResult {{ ok: true, value: {high} }};
}}"
    )
    .unwrap();
}
