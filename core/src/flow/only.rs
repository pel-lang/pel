use crate::parse::Function;
use std::sync::OnceLock;

static NAME: OnceLock<String> = OnceLock::new();

pub fn look(name: &str) {
    let _ = NAME.set(name.to_string());
}

pub(super) fn index(function: &Function) -> Result<Option<usize>, String> {
    let Some(name) = NAME.get() else {
        return Ok(None);
    };
    let mut all = function.helpers.iter().chain([function]);
    let found = all.position(|f| f.name == *name && f.system.is_none() && f.team.is_none());
    let missing = || format!("'{name}' has no claims of its own in this program");
    found.map(Some).ok_or_else(missing)
}
