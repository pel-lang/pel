use pel_core::flow::proof_frames;
use pel_core::parse::{self, place::Places, Guard, Line, Stmt};
use std::collections::BTreeSet;
use std::fmt::Write;

fn condition<'a>(guard: &'a Guard, calls: &mut BTreeSet<&'a str>) {
    match guard {
        Guard::Test(..) => {}
        Guard::Not(a) => condition(a, calls),
        Guard::And(a, b) | Guard::Or(a, b) => {
            condition(a, calls);
            condition(b, calls);
        }
        Guard::Do(body, a) => {
            direct(body, calls);
            condition(a, calls);
        }
    }
}

fn direct<'a>(body: &'a [Line], calls: &mut BTreeSet<&'a str>) {
    for Line(_, stmt) in body {
        match stmt {
            Stmt::Call(name, _) | Stmt::BindCall(_, name, ..) | Stmt::Unpack(_, name, _) => {
                calls.insert(name);
            }
            Stmt::For(_, _, _, inner) | Stmt::While(_, inner) | Stmt::Loop(inner) => {
                direct(inner, calls);
            }
            Stmt::If(test, yes, no) => {
                condition(test, calls);
                direct(yes, calls);
                direct(no, calls);
            }
            Stmt::Inline(inner) => {
                direct(&inner.head, calls);
                direct(&inner.body, calls);
            }
            Stmt::Let(..)
            | Stmt::Set(..)
            | Stmt::Snapshot(..)
            | Stmt::Write(..)
            | Stmt::Assert(..)
            | Stmt::State(..)
            | Stmt::Invariant(..)
            | Stmt::Per(..)
            | Stmt::Level(..)
            | Stmt::Apply(..)
            | Stmt::Continue
            | Stmt::Break
            | Stmt::Return(..)
            | Stmt::Give(..) => {}
        }
    }
}

fn declarations(source: &str, selected: &parse::Function) -> Vec<(String, String)> {
    let places = Places::of(source);
    let mut rows = Vec::new();
    for unit in selected.helpers.iter().chain([selected]) {
        let kind = if unit.system.is_some() {
            "system"
        } else if unit.name.contains('#') {
            "generated"
        } else if unit.inline {
            "inline"
        } else {
            "function"
        };
        let (line, module) = places.origin(unit.line);
        let mut calls = BTreeSet::new();
        direct(&unit.body, &mut calls);
        let calls = calls.into_iter().collect::<Vec<_>>().join(" ");
        let pages = unit
            .pages
            .iter()
            .map(|p| places.origin(p.line).0.to_string());
        let pages = pages.collect::<Vec<_>>().join(" ");
        let row = format!(
            "{kind}\t{module}\t{line}\t{}\t{}\t{}\t{}\t{pages}\t{calls}",
            unit.effects,
            unit.requires.len() - unit.tables.len(),
            unit.ensures.len(),
            unit.releases.len(),
        );
        rows.push((unit.name.clone(), row));
    }
    rows
}

pub fn members(source: &str) -> Result<String, String> {
    let selected = parse::parse(source)?;
    Ok(inventory(source, &selected))
}

pub fn inventory(source: &str, selected: &parse::Function) -> String {
    let mut out = String::new();
    for (name, row) in declarations(source, selected) {
        writeln!(out, "{name}\t{row}").unwrap();
    }
    out
}

pub fn units(source: &str, system: &str) -> Result<String, String> {
    let selected = parse::parse(source)?;
    let rows = declarations(source, &selected);
    let frames = proof_frames(selected, system)?;
    let mut out = String::new();
    for (name, row) in rows {
        let mut blockers = Vec::new();
        let mut words = String::new();
        if let Some(frame) = frames.get(&name) {
            if frame.page_wrapper.is_some() {
                blockers.push("pages");
            }
            if frame.extended() {
                blockers.push("extended_call_frame");
            }
            words = format!(
                "{} {} {} {}",
                frame.inputs,
                frame.locals,
                frame.page_wrapper.unwrap_or(0),
                frame.limit()
            );
        }
        let blockers = blockers.join(" ");
        writeln!(out, "{name}\t{row}\t{words}\t{blockers}").unwrap();
    }
    Ok(out)
}
