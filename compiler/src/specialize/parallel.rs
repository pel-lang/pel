use super::*;
use crate::specialize::syntax::Call;

const REFERENCE: &str = r#"
fn together() -> error with alloc {
    let mut first = 0;
    match try left() {
        ok {}
        error(code) { first = code; }
    }
    match try right() {
        ok {}
        error(code) { if first == 0 { return code; } }
    }
    return first;
}
"#;

pub(super) struct Pair {
    line: usize,
    operations: [(String, usize); 2],
}

#[derive(Default)]
pub(super) struct Pairs(BTreeMap<String, Pair>);

impl Pairs {
    pub(super) fn select(&mut self, site: Call<'_>) -> Result<()> {
        let line = site.line;
        let [a, b]: [Expr; 2] = std::mem::take(site.operands)
            .try_into()
            .map_err(|_| format!("line {line}: expected parallel(first(...), second(...))"))?;
        let mut split = |x: Expr| {
            let Kind::Call(worker, types, mut values, false) = x.kind else {
                return Err(format!(
                    "line {line}: expected parallel(first(...), second(...))"
                ));
            };
            if !types.is_empty() {
                return Err(format!(
                    "line {line}: expected a specialized parallel worker"
                ));
            }
            let n = values.len();
            site.operands.append(&mut values);
            Ok((worker, n))
        };
        let left = split(a)?;
        let right = split(b)?;
        let name = format!(
            "scoped.{}.{}.{}.{}.{}",
            left.1,
            right.1,
            left.0.len(),
            left.0,
            right.0
        );
        if name.len() > u16::MAX as usize - 32 {
            return Err(format!("line {line}: parallel worker names are too long"));
        }
        site.name.clone_from(&name);
        self.0.entry(name).or_insert(Pair {
            line,
            operations: [left, right],
        });
        Ok(())
    }

    pub(super) fn emit(self, out: &mut Concrete) -> Result<()> {
        if self.0.is_empty() {
            return Ok(());
        }
        let template = crate::parse::parse(REFERENCE)?.functions.remove(0);
        let targets = out
            .functions
            .iter()
            .enumerate()
            .map(|(i, f)| (f.name.clone(), i))
            .collect::<BTreeMap<_, _>>();
        for (name, Pair { line, operations }) in self.0 {
            let mut f = template.clone();
            f.name = name;
            f.line = line;
            let mut calls = f.body.iter_mut().filter_map(|s| match &mut s.kind {
                Action::Match(Subject::Attempt, e, _) => Some(e),
                _ => None,
            });
            let mut ids = [0; 2];
            for ((worker, count), id) in operations.into_iter().zip(&mut ids) {
                *id = *targets.get(&worker).ok_or_else(|| {
                    format!("line {line}: expected a Pel function as a parallel worker")
                })?;
                let task = &out.functions[*id];
                if task.name == "main"
                    || task.cleanup.is_some()
                    || task.generative
                    || !matches!(task.specification, Specification::Inline)
                {
                    return Err(format!(
                        "line {line}: expected an ordinary Pel function as a parallel worker"
                    ));
                }
                if task.result != ResultType::Status {
                    return Err(format!(
                        "line {line}: parallel worker '{worker}' needs result type error"
                    ));
                }
                if task.effects == Effects::Io {
                    return Err(format!(
                        "line {line}: parallel worker '{worker}' has I/O effects"
                    ));
                }
                if task.inputs.len() != count {
                    return Err(format!(
                        "line {line}: parallel worker '{worker}' expects {} arguments",
                        task.inputs.len()
                    ));
                }
                let mut operands = vec![];
                for &(_, ty) in &task.inputs {
                    if !matches!(
                        ty,
                        Type::Number(_)
                            | Type::Bool
                            | Type::View(..)
                            | Type::Record(_, Mode::Shared | Mode::Unique)
                    ) {
                        return Err(format!("line {line}: parallel workers take scalar arguments or borrow records and slices"));
                    }
                    let arg = format!("arg{}", f.inputs.len());
                    operands.push(Expr {
                        line,
                        kind: Kind::Name(arg.clone()),
                    });
                    f.inputs.push((arg, ty));
                }
                let call = calls.next().ok_or("missing parallel operation")?;
                call.line = line;
                call.kind = Kind::Call(worker, Arguments::default(), operands, false);
            }
            out.workers.insert(out.functions.len(), ids);
            out.functions.push(f);
        }
        Ok(())
    }
}
