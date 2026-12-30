use super::super::{choose_from, Entries, Imports};
use super::{projectable, Focus, Isolates, Origins, SOURCE};
use crate::parse::{Function, Launch};

#[derive(Default)]
pub struct Retained {
    focus: Focus,
    parser: Launch,
    selected: Option<String>,
    bodies: Isolates,
}

impl Retained {
    fn select(
        &mut self,
        index: &Imports,
        src: &str,
        name: &str,
        used: &[&str],
    ) -> Result<String, String> {
        if let Some(edits) = self.focus.edits(src, name, used) {
            if let Some(chosen) = self.focus.proof.render(&edits) {
                return Ok(chosen);
            }
        }
        let mut origins = Origins::default();
        let (text, _, modules) = choose_from(src, name, index.files(used), Some(&mut origins))?;
        self.focus = projectable(&modules)
            .and_then(|files| Focus::new(&files, name, origins, &text))
            .unwrap_or_default();
        Ok(text)
    }

    pub fn inventory(
        &mut self,
        index: &Imports,
        src: &str,
        name: &str,
        used: &[&str],
    ) -> Result<(&str, Function), String> {
        self.selected = None;
        let text = self.select(index, src, name, used)?;
        let program = self.parser.program(&text)?;
        Ok((self.selected.insert(text), program))
    }

    pub fn entries(&mut self, names: &[String]) -> Result<Vec<Result<String, String>>, String> {
        let src = self
            .selected
            .as_deref()
            .ok_or("expected a selected program")?;
        if src.len().saturating_mul(names.len()) > 16 * SOURCE {
            return Err("use file-based projection for this many entries".into());
        }
        if names.iter().all(|n| self.bodies.outputs.contains_key(n)) {
            if let Some(saved) = self.bodies.apply(src) {
                return Ok(names.iter().map(|n| Ok(saved[n].clone())).collect());
            }
        }
        let entries = Entries::new(src, &[])?;
        self.bodies = Isolates::default();
        Ok(names
            .iter()
            .map(|n| self.bodies.record(&entries, n))
            .collect())
    }
}
