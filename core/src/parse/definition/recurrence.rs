use super::{
    head, path::Iteration, Builder, Condition, Expr, Function, Input, Line, Scalar, Stmt, Term,
    Token, Width, Word,
};
use crate::model::Cmp;
use std::fmt::Write;

pub(super) struct Turn<'a> {
    accumulator: &'a str,
    seed: &'a Expr,
    index: &'a str,
    high: &'a Expr,
    updates: &'a [Line],
    exit: &'a Line,
}

fn updates(lines: &[Line]) -> bool {
    lines.iter().all(|line| match &line.1 {
        Stmt::Let(..)
        | Stmt::Set(..)
        | Stmt::BindCall(..)
        | Stmt::Unpack(..)
        | Stmt::Assert(_)
        | Stmt::State(_)
        | Stmt::Apply(..) => true,
        Stmt::If(_, yes, no) => updates(yes) && updates(no),
        _ => false,
    })
}

pub(super) fn counted<'a>(function: &'a Function, header: &head::Head) -> Option<Turn<'a>> {
    let (Line(_, first), rest) = function.body.split_first()?;
    let Stmt::Let(accumulator, seed, true, None | Some(Width::Word)) = first else {
        return None;
    };
    let (exit, loop_body) = rest.split_last()?;
    let Stmt::Return(Expr::Name(result)) = &exit.1 else {
        return None;
    };
    if accumulator != result
        || function.result != Width::Word
        || !function.others.is_empty()
        || function.helpers.iter().any(|h| h.signature.has_writes())
        || header
            .given
            .iter()
            .flatten()
            .any(|(name, _)| !name.is_empty())
        || function
            .signature
            .scalars
            .iter()
            .any(|a| a.name.contains('.'))
    {
        return None;
    }
    let (index, high, body) = match loop_body {
        [Line(_, Stmt::For(index, Expr::Num(0), high, turn))] => (index, high, turn.as_slice()),
        [Line(_, start), Line(_, Stmt::While(crate::parse::Pace::Test(c), turn))] => {
            let Condition(Expr::Name(test), Cmp::Lt, high) = c else {
                return None;
            };
            let Stmt::Let(index, Expr::Num(0), true, None | Some(Width::Word)) = start else {
                return None;
            };
            let [body @ .., Line(_, Stmt::Set(next, Expr::Plus(previous, step)))] = turn.as_slice()
            else {
                return None;
            };
            if test != index
                || next != index
                || !matches!(&**previous, Expr::Name(name) if name == index)
                || **step != Expr::Num(1)
            {
                return None;
            }
            (index, high, body)
        }
        _ => return None,
    };
    let body = match body {
        [Line(_, Stmt::Invariant(_)), rest @ ..] => rest,
        other => other,
    };
    updates(body).then_some(Turn {
        accumulator,
        seed,
        index,
        high,
        updates: body,
        exit,
    })
}

pub(super) fn state() -> Word {
    Word::Name("path_word_state".into(), Scalar::Word)
}

impl Turn<'_> {
    pub(super) fn lower(
        self,
        builder: &mut Builder,
        function: &Function,
        header: &head::Head,
        tokens: &[Token],
    ) -> Result<(Vec<Input>, Term), String> {
        let (params, mut scope) = builder.parameters(function, header, tokens)?;
        let mut bound = |expr: &Expr| {
            if !matches!(expr, Expr::Num(_) | Expr::Name(_) | Expr::Length(_)) {
                return Err(
                    "expected a number, word or length for the initial state and loop bound".into(),
                );
            }
            let word = builder.value(expr, &scope, &mut vec![])?;
            Scalar::Word.accepts(word.shape())?;
            Ok::<_, String>(word)
        };
        let initial = bound(self.seed)?;
        let end = bound(self.high)?;
        scope
            .locals
            .push((self.accumulator, true, state(), Scalar::Word));
        scope
            .locals
            .push((self.index, false, Word::Query, Scalar::Word));
        let mut lines = self.updates.to_vec();
        lines.push(self.exit.clone());
        let body = builder.guarded(&lines, scope, &[], 0)?;
        builder.graph.iteration = Some(Iteration::Fold { initial, end });
        Ok((params, body))
    }
}

fn list(items: impl Iterator<Item = String>) -> String {
    items.map(|s| format!("{s}, ")).collect()
}

pub(super) fn claim(params: &[Input], high: &Word) -> String {
    let args = list(params.iter().map(Input::source));
    let high = high.source();
    format!("result == path_word_fold({args}{high}), path_word_valid({args}{high})")
}

pub(super) fn wrapper(text: &mut String, params: &[Input], initial: &Word, high: &Word, run: bool) {
    let formal = list(params.iter().map(Input::parameter));
    let args = list(params.iter().map(Input::to_string));
    let i = Word::Query;
    let state = state();
    if run {
        let formal = formal.trim_end_matches(", ");
        writeln!(
            text,
            "fn path_result({formal}) -> PathResult {{
    let mut {state} = {initial};
    for {i} in 0..{high} {{
        let path_word_next = path_word_turn({args}{i}, {state});
        if !path_word_next.ok {{ return path_word_next; }}
        {state} = path_word_next.value;
    }}
    return PathResult {{ ok: true, value: {state} }};
}}"
        )
        .unwrap();
    } else {
        writeln!(
            text,
            "spec fn path_word_fold({formal}path_word_end: usize) -> usize {{
    if path_word_end == 0 {{ {initial} }} else {{
        let {i} = path_word_end - 1;
        let {state} = path_word_fold({args}path_word_end - 1);
        path_word_turn({args}{i}, {state}).value
    }}
}}
spec fn path_word_valid({formal}path_word_count: usize) -> bool {{
    if path_word_count == 0 {{ true }} else {{
        let {i} = path_word_count - 1;
        path_word_valid({args}path_word_count - 1) &&
            path_word_turn({args}{i}, path_word_fold({args}{i})).ok
    }}
}}"
        )
        .unwrap();
    }
}
