use super::{contract, generate, scan, Generated, Guard};
use crate::parse::place::{excerpt, Places};
use graph::Frame;
use input::Argument;

mod graph;
mod input;
mod requirements;
mod sample;

enum Issue {
    Undefined(usize, String),
    Outside(usize),
    Inconclusive(&'static str),
}

const UNKNOWN: Issue = Issue::Inconclusive("could not interpret the guarded path");
const LIMIT: Issue = Issue::Inconclusive("evaluation limit reached");
const STEPS: usize = 262_144;

impl Generated {
    fn trial(
        &self,
        guards: &[(usize, Guard)],
        values: &[Argument],
        fuel: &mut usize,
    ) -> Result<String, Issue> {
        let frame = Frame::start(&self.params, values)?;
        frame.requires(guards, fuel)?;
        frame.run(self, fuel)
    }

    fn report(&self, src: &str, values: &[Argument], result: Result<String, Issue>) -> String {
        let args = self
            .params
            .iter()
            .zip(values)
            .map(|(p, v)| format!("{}={v}", p.source()))
            .collect::<Vec<_>>()
            .join(" ");
        let place = |line| format!("line {} {}", Places::of(src).line(line), excerpt(src, line));
        let result = match result {
            Ok(value) => format!("defined, {value}"),
            Err(Issue::Outside(line)) => format!("outside requires at {}", place(line)),
            Err(Issue::Undefined(line, why)) => format!("undefined at {}\n  {why}", place(line)),
            Err(Issue::Inconclusive(why)) => format!("inconclusive, {why}"),
        };
        let space = if args.is_empty() { "" } else { " " };
        format!("{}{space}{args}\n  {result}\n", self.function.name)
    }
}

pub fn definition_example(src: &str, request: &str) -> Result<String, String> {
    if request.len() > 65536 {
        return Err("a definition example accepts at most 65536 bytes of input".into());
    }
    let model = generate(src)?;
    let args = request.lines().collect::<Vec<_>>();
    let (values, count) = match args.as_slice() {
        ["example", given @ ..] => (model.supplied(given)?, None),
        ["sample", n] => {
            let n = n
                .parse::<usize>()
                .ok()
                .filter(|n| (1..=256).contains(n))
                .ok_or("--sample takes a count from 1 to 256")?;
            (vec![], Some(n))
        }
        _ => return Err("expected an example or a sample count".into()),
    };
    let result = match contract::requirements(&model.function, &model.header, &scan(src)?) {
        Err(_) if count.is_none() => model.report(
            src,
            &values,
            Err(Issue::Inconclusive("unsupported entry requirement")),
        ),
        Err(reason) => format!("inconclusive, {reason}\n"),
        Ok(guards) => match count {
            None => {
                let mut fuel = STEPS;
                let result = model.trial(&guards, &values, &mut fuel);
                model.report(src, &values, result)
            }
            Some(n) => model.samples(src, &guards, n),
        },
    };
    Ok(format!("advisory definition example\n{result}"))
}
