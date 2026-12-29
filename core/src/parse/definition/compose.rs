use super::{
    path::Failure, store, Builder, Call, Expr, Function, Guard, Input, Line, Next, Operation, Path,
    Results, Scope, Slice, Stmt, Term, Word,
};
use std::collections::BTreeMap;
use std::rc::Rc;

pub(super) type Templates = BTreeMap<String, Rc<Template>>;

pub(super) struct Template {
    params: Vec<Input>,
    body: Vec<Line>,
    guards: Vec<(usize, Guard)>,
}

pub(super) struct Frame<'a> {
    outer: Scope<'a>,
    result: Results,
    site: usize,
    aliases: BTreeMap<&'a str, Slice>,
    bind: Option<Vec<(&'a str, bool)>>,
    rest: &'a [Line],
    next: &'a Next<'a>,
    depth: usize,
}

impl Scope<'_> {
    pub(super) fn result<'a>(&'a self, builder: &'a Builder) -> &'a Results {
        self.frame
            .map_or(&builder.graph.result, |frame| &frame.result)
    }

    pub(super) fn view(&self, builder: &Builder, name: &str) -> Result<Slice, String> {
        match self.frame {
            None => builder.slice(name),
            Some(frame) => frame
                .aliases
                .get(name)
                .cloned()
                .ok_or_else(|| format!("expected a slice named '{name}'")),
        }
    }
}

impl Frame<'_> {
    pub(super) fn resume(
        &self,
        builder: &mut Builder,
        inner: &Scope,
        values: Vec<Word>,
        ops: &mut Vec<Operation>,
    ) -> Result<Term, String> {
        let mut outer = self.outer.clone();
        outer.writes = inner.writes.clone();
        if let Some(bindings) = &self.bind {
            for ((&(dest, writable), value), kind) in
                bindings.iter().zip(values).zip(&self.result.0)
            {
                if dest != "_" {
                    outer.locals.push((dest, writable, value, kind.field()));
                }
            }
            builder.body(self.rest, outer, self.next, self.depth + 1)
        } else {
            ops.push(Operation::Line(self.site));
            builder.finish_values(&outer, values, None, ops)
        }
    }
}

impl Builder {
    pub(super) fn record(
        &mut self,
        helper: &Function,
        head: &super::head::Head,
        params: &[Input],
        body: Term,
        guards: Vec<(usize, Guard)>,
    ) -> Result<(usize, String), String> {
        let outputs = self.outputs().cloned().collect::<Vec<_>>();
        let mut formal = params.to_vec();
        if !outputs.is_empty() {
            formal.push(Input::Scalar(Word::Query));
        }
        let target = self.graph.step(formal, body)?;
        let claim = store::claim(
            &format!("path_step_{target}"),
            params,
            &outputs,
            &Default::default(),
            head,
        );
        if !self.slices.is_empty() {
            self.templates.insert(
                helper.name.clone(),
                Rc::new(Template {
                    params: params.to_vec(),
                    body: helper.body.clone(),
                    guards,
                }),
            );
        }
        Ok((target, claim))
    }

    pub(super) fn guarded<'a>(
        &mut self,
        lines: &'a [Line],
        scope: Scope<'a>,
        guards: &[(usize, Guard)],
        depth: usize,
    ) -> Result<Term, String> {
        let mut body = self.body(lines, scope.clone(), &Next::End, depth)?;
        for (line, guard) in guards.iter().rev() {
            body = self.guard(
                guard,
                &scope,
                body,
                Path::Fail(Failure::Requires(*line)).into(),
                true,
            )?;
        }
        Ok(body)
    }

    pub(super) fn mutating(&self, name: &str) -> bool {
        self.helpers.get(name).is_some_and(|helper| {
            helper
                .params
                .iter()
                .any(|p| matches!(p, Input::Slice(s) if s.writable))
        })
    }

    pub(super) fn compose<'a>(
        &mut self,
        Line(site, stmt): &'a Line,
        names: &Scope<'a>,
        rest: &'a [Line],
        next: &'a Next<'a>,
        depth: usize,
        ops: &mut Vec<Operation>,
    ) -> Result<Option<Term>, String> {
        let (bind, name, args) = match stmt {
            Stmt::BindCall(dest, name, args, writable) => {
                (Some(vec![(dest.as_str(), *writable)]), name, args)
            }
            Stmt::Unpack(bindings, name, args) => {
                let places = bindings
                    .iter()
                    .map(|(x, writable)| (x.as_str(), *writable))
                    .collect();
                (Some(places), name, args)
            }
            Stmt::Call(name, args) => (None, name, args),
            _ => return Ok(None),
        };
        let Some(template) = self.templates.get(name).cloned() else {
            return Ok(None);
        };
        if !self.mutating(name) && !template.params.iter().zip(args).any(|(param, arg)| {
            matches!((param, arg), (Input::Slice(_), Expr::Name(x)) if names.view(self, x).is_ok_and(|s| names.changed(&s)))
        }) {
            return Ok(None);
        }
        let Call(target, mut actuals) = self.arguments(name, args, names, ops, true)?;
        let result = self.helpers[name].result.clone();
        let tail = if let Some(bindings) = &bind {
            result.arity(bindings.len())?;
            false
        } else {
            names.result(self).fits(&result)?
        };
        let mut locals = vec![];
        let mut aliases = BTreeMap::new();
        let mut seen = BTreeMap::new();
        for (param, arg) in template.params.iter().zip(&actuals) {
            match (param, arg) {
                (Input::Scalar(Word::Name(x, kind)), Input::Scalar(word)) => {
                    locals.push((x.as_str(), false, word.clone(), *kind));
                }
                (Input::Slice(formal), Input::Slice(actual)) => {
                    if seen
                        .insert(actual.name.clone(), formal.writable)
                        .is_some_and(|w| w || formal.writable)
                    {
                        return Err(format!(
                            "overlapping borrows of '{}' in '{name}'",
                            actual.name
                        ));
                    }
                    aliases.insert(formal.name.as_str(), actual.clone());
                }
                _ => return Err(format!("unexpected argument to '{name}'")),
            }
        }
        if tail && names.frame.is_none() && names.writes.is_empty() {
            let destinations = template.params.iter().filter_map(|param| match param {
                Input::Slice(s) if s.writable => aliases.get(s.name.as_str()),
                _ => None,
            });
            if destinations.eq(self.outputs()) {
                actuals.push(Input::Scalar(Word::Query));
                return Ok(Some(Path::Tail(Call(target, actuals)).into()));
            }
        }
        let frame = Frame {
            outer: names.clone(),
            result,
            site: *site,
            aliases,
            bind,
            rest,
            next,
            depth,
        };
        let scope = Scope {
            locals,
            writes: names.writes.clone(),
            frame: Some(&frame),
        };
        let body = self.guarded(&template.body, scope, &template.guards, depth + 1)?;
        Ok(Some(body))
    }
}
