use super::document::{Contracts, Document, Item, Kind, Member};
use crate::parse::{Role, Use};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

type Key = (String, String);
type Result<T> = std::result::Result<T, String>;

#[derive(Clone, Debug)]
pub struct Binding {
    pub module: String,
    pub name: String,
    pub resolved: String,
    pub offset: usize,
    pub source: std::ops::Range<usize>,
    pub interface_end: usize,
    pub record: bool,
    pub signature: bool,
    pub constant: bool,
    pub sealed: bool,
    pub private: bool,
    pub requirements: Vec<String>,
    pub(super) translation: Translation,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Policy {
    pub module: String,
    pub name: String,
    pub text: Arc<str>,
}

#[derive(Debug, PartialEq, Eq)]
pub struct Source {
    pub module: String,
    pub text: Arc<str>,
    pub links: BTreeMap<String, (String, String)>,
}

#[derive(Debug, Default)]
pub(super) struct Selection {
    pub program: String,
    pub declarations: Vec<Binding>,
    pub entry: usize,
    pub inputs: Vec<Source>,
    pub policies: Vec<Policy>,
    pub contracts: Vec<Policy>,
}

#[derive(Clone, Debug)]
pub(super) struct Translation {
    symbol: String,
    references: BTreeMap<String, String>,
}

impl Translation {
    pub(super) fn alias(&self, resolved: &str) -> Option<&str> {
        let mut matches = self.references.iter().filter(|(_, name)| *name == resolved);
        let (name, _) = matches.next()?;
        matches.next().is_none().then_some(name.as_str())
    }

    pub fn render(&self, item: &Item, member: &Member) -> Result<(String, usize)> {
        let mut text = item.raw[member.begin..member.label].to_owned();
        text.push_str(&self.symbol);
        let mut from = member.label + member.name.len();
        let mut header = None;
        let sites = sites(item, member)?;
        let locals = &item.uses()?.locals;
        let used = self
            .references
            .values()
            .map(String::as_str)
            .collect::<BTreeSet<_>>();
        let mut local = BTreeMap::new();
        for site in sites.iter().filter(|site| site.usage == Use::Operation) {
            if !local.contains_key(&site.name) {
                let mut symbol = site.name.clone();
                while used.contains(symbol.as_str())
                    || local.values().any(|v| *v == symbol)
                    || (symbol != site.name && locals.contains(&symbol))
                {
                    symbol.push('_');
                }
                local.insert(&site.name, symbol);
            }
        }
        for site in sites {
            if header.is_none() && site.at >= member.header {
                header = Some(text.len() + member.header - from);
            }
            text.push_str(&item.raw[from..site.at]);
            let symbol = if site.usage == Use::Operation {
                local.get(&site.name)
            } else {
                self.references.get(&site.name)
            }
            .ok_or("unresolved reference")?;
            text.extend(item.raw[site.at..site.label].matches('\n'));
            match site.usage {
                Use::Item(Role::Function) if locals.contains(symbol) => text.push_str(" ::"),
                Use::Shorthand if symbol != &site.name => {
                    text.push_str(&site.name);
                    text.push_str(": ");
                }
                _ => {}
            }
            text.push_str(symbol);
            from = site.end;
        }
        let header = header.unwrap_or_else(|| text.len() + member.header - from);
        text.push_str(&item.raw[from..member.end]);
        Ok((text, header))
    }
}

fn sites<'a>(item: &'a Item, m: &Member) -> Result<&'a [crate::parse::Reference]> {
    let sites = &item.uses()?.sites;
    let start = sites.partition_point(|s| s.at < m.begin);
    let end = sites.partition_point(|s| s.at < m.end);
    Ok(&sites[start..end])
}

struct Unit {
    module: String,
    base: usize,
    item: Arc<Item>,
    links: BTreeMap<String, Key>,
}

impl Unit {
    fn emit(
        self,
        selection: &mut Selection,
        symbols: &BTreeMap<Key, String>,
        root: &Key,
    ) -> Result<()> {
        let Self {
            item,
            module,
            base,
            links,
        } = self;
        if item.kind == Kind::Policy {
            selection.policies.push(Policy {
                module,
                name: item.name.clone(),
                text: Arc::clone(&item.raw),
            });
            return Ok(());
        }
        let item = item.as_ref();
        let mut cursor = item.begin;
        for m in &item.members {
            if let Some(text) = item.contracts.get(&m.name) {
                selection.contracts.push(Policy {
                    module: module.clone(),
                    name: m.name.clone(),
                    text: Arc::clone(text),
                });
            }
            selection.program.push_str(&item.raw[cursor..m.begin]);
            let key = (module.clone(), m.name.clone());
            let resolved = symbols[&key].clone();
            let references = sites(item, m)?
                .iter()
                .filter(|s| s.usage != Use::Operation)
                .map(|s| (s.name.clone(), symbols[&links[&s.name]].clone()))
                .collect::<BTreeMap<_, _>>();
            let requirements = references.values().cloned().collect();
            let translation = Translation {
                symbol: resolved.clone(),
                references,
            };
            let start = selection.program.len();
            let (part, header) = translation.render(item, m)?;
            selection.program.push_str(&part);
            let end = selection.program.len();
            if key == *root {
                selection.entry = selection.declarations.len();
            }
            selection.declarations.push(Binding {
                module: module.clone(),
                name: m.name.clone(),
                resolved,
                offset: base + m.begin,
                source: start..end,
                interface_end: if m.role != Role::Function {
                    end
                } else {
                    start + header
                },
                record: m.role == Role::Record,
                signature: m.role == Role::Signature,
                constant: m.role == Role::Constant,
                sealed: item.kind == Kind::Seal,
                private: m.private,
                requirements,
                translation,
            });
            cursor = m.end;
        }
        selection.program.push_str(&item.raw[cursor..]);
        selection.program.push('\n');
        selection.inputs.push(Source {
            module,
            text: Arc::from(&item.raw[item.begin..]),
            links,
        });
        Ok(())
    }
}

fn symbols(units: &[Unit]) -> Result<BTreeMap<Key, String>> {
    let mut counts = BTreeMap::new();
    let mut reserved = BTreeSet::new();
    let mut boundary = BTreeSet::new();
    for u in units {
        if u.item.kind != Kind::Policy {
            reserved.extend(u.item.uses()?.locals.iter().cloned());
        }
        for m in &u.item.members {
            if matches!(m.role, Role::Record | Role::Signature) {
                if !m.name.as_bytes()[0].is_ascii_uppercase()
                    || matches!(m.name.as_str(), "T" | "Buffer")
                {
                    let kind = if m.role == Role::Record {
                        "record"
                    } else {
                        "signature"
                    };
                    return Err(format!("invalid {kind} name '{}'", m.name));
                }
            } else if m.role == Role::Constant && !crate::values::valid_name(&m.name) {
                return Err(format!("invalid constant name '{}'", m.name));
            } else if crate::specialize::reserved(&m.name) {
                return Err(format!("reserved function '{}'", m.name));
            }
            if m.public && !boundary.insert(m.name.clone()) {
                return Err(format!("duplicate machine symbol '{}'", m.name));
            }
            *counts.entry(m.name.clone()).or_insert(0usize) += 1;
        }
    }
    let mut occupied = reserved.clone();
    occupied.extend(counts.keys().cloned());
    let mut symbols = BTreeMap::new();
    for u in units {
        for m in &u.item.members {
            let mut symbol = m.name.clone();
            if !m.public
                && (m.generic
                    || counts[&symbol] > 1
                    || m.role != Role::Function && reserved.contains(&symbol))
            {
                let ns = match m.role {
                    Role::Record | Role::Signature => "Type",
                    Role::Function => "local",
                    Role::Constant => "value",
                };
                symbol = format!("{ns}{}_{}_{}", u.module.len(), u.module, m.name);
                while !occupied.insert(symbol.clone()) {
                    symbol.push('_');
                }
            }
            symbols.insert((u.module.clone(), m.name.clone()), symbol);
        }
    }
    Ok(symbols)
}

struct Scope<'a> {
    documents: &'a BTreeMap<String, Document>,
    contracts: &'a BTreeMap<String, Contracts>,
    body: Option<(&'a str, &'a Document)>,
}

impl<'a> Scope<'a> {
    fn get(&self, name: &str) -> Result<&'a Document> {
        let file = self
            .body
            .filter(|(module, _)| *module == name)
            .map(|(_, doc)| doc)
            .or_else(|| self.documents.get(name))
            .ok_or_else(|| format!("no module '{name}'"))?;
        file.status().map_err(|err| format!("{name}: {err}"))?;
        Ok(file)
    }

    fn check_modules(&self, root: &str) -> Result<()> {
        let mut todo = vec![root];
        let mut done = BTreeSet::new();
        while let Some(current) = todo.pop() {
            if !done.insert(current) {
                continue;
            }
            let document = self.get(current)?;
            let mut qualifiers = BTreeSet::new();
            for item in document.imports() {
                if let Some(alias) = item.qualifier() {
                    if !qualifiers.insert(alias) {
                        return Err(format!(
                            "repeated module qualifier '{alias}' in module '{current}'"
                        ));
                    }
                }
                todo.push(&item.name);
                let Kind::Import(names) = &item.kind else {
                    continue;
                };
                let file = self.get(&item.name)?;
                for (alias, name) in names {
                    let Some((_, origin)) = file.get(name) else {
                        return Err(format!("missing '{name}' in module '{}'", item.name));
                    };
                    let m = origin.member(name);
                    if m.private {
                        return Err(format!("'{name}' is private to its seal"));
                    }
                    if matches!(m.role, Role::Record | Role::Signature)
                        && (!alias.as_bytes()[0].is_ascii_uppercase() || alias == "Buffer")
                        || m.role == Role::Function && crate::specialize::reserved(alias)
                        || m.role == Role::Constant && !crate::values::valid_name(alias)
                    {
                        return Err(format!("invalid import alias '{alias}'"));
                    }
                }
            }
        }
        Ok(())
    }

    fn lookup(&self, home: &str, caller: &Item, name: &str) -> Result<Option<Key>> {
        let file = self.get(home)?;
        if let Some((alias, member)) = name.split_once("::") {
            let source = file
                .imports()
                .iter()
                .find(|item| item.qualifier() == Some(alias))
                .ok_or_else(|| format!("unknown module qualifier '{alias}' in module '{home}'"))?;
            let Some((_, item)) = self.get(&source.name)?.get(member) else {
                return Err(format!("missing '{member}' in module '{}'", source.name));
            };
            if item.member(member).private {
                return Err(format!("'{name}' is private to its seal"));
            }
            return Ok(Some((source.name.clone(), member.to_owned())));
        }
        let mut result = None;
        if let Some((_, local)) = file.get(name) {
            if local.member(name).private && local.name != caller.name {
                return Err(format!("'{name}' is private to its seal"));
            }
            result = Some((home.to_owned(), name.to_owned()));
        }
        for item in file.imports() {
            let Kind::Import(names) = &item.kind else {
                continue;
            };
            let actual = if names.is_empty() {
                name
            } else if let Some(n) = names.get(name) {
                n
            } else {
                continue;
            };
            let Some((_, source)) = self.get(&item.name)?.get(actual) else {
                continue;
            };
            if source.member(actual).private {
                continue;
            }
            if result.is_some() {
                return Err(format!("ambiguous '{name}' in module '{home}'"));
            }
            result = Some((item.name.clone(), actual.to_owned()));
        }
        Ok(result)
    }

    fn resolve(&self, home: &str, caller: &Item, name: &str, role: Role) -> Result<Key> {
        let result = self.lookup(home, caller, name)?;
        let kind = match role {
            Role::Record => "record",
            Role::Signature => "function signature",
            Role::Function => "call to",
            Role::Constant => "constant",
        };
        let (module, original) =
            result.ok_or_else(|| format!("unknown {kind} '{name}' in module '{home}'"))?;
        let (_, item) = self.get(&module)?.get(&original).unwrap();
        let actual = item.member(&original).role;
        if actual != role && !(role == Role::Record && actual == Role::Signature) {
            return Err(format!(
                "wrong declaration kind for '{name}' in module '{home}'"
            ));
        }
        Ok((module, original))
    }

    fn visit(&self, home: &str, target: &str) -> Result<Selection> {
        self.check_modules(home)?;
        let root = (home.to_owned(), target.to_owned());
        let mut todo = vec![(root.clone(), false)];
        let mut reached = BTreeSet::new();
        let mut pending = BTreeMap::new();
        let mut units = Vec::new();
        while let Some(((module, name), emit)) = todo.pop() {
            let (base, item) = self
                .get(&module)?
                .get(&name)
                .ok_or_else(|| format!("no definition '{name}' in module '{module}'"))?;
            let group = (module.clone(), item.name.clone());
            if emit {
                units.push(pending.remove(&group).unwrap());
                continue;
            }
            if reached.is_empty() {
                let m = item.member(&name);
                if m.role != Role::Function || m.private || item.kind == Kind::Policy {
                    return Err(format!("'{target}' is not an accessible source function"));
                }
            }
            if !reached.insert(group.clone()) {
                continue;
            }
            todo.push((group.clone(), true));
            let item = item
                .bind(self.contracts.get(&module))
                .map_err(|why| format!("{module}.{}: {why}", item.name))?;
            let mut links = BTreeMap::new();
            if item.kind != Kind::Policy {
                let names = &item
                    .uses()
                    .map_err(|why| format!("{module}.{}: {why}", item.name))?
                    .names;
                for (candidate, role) in names.iter().rev() {
                    let key = self.resolve(&module, &item, candidate, *role)?;
                    links.insert(candidate.clone(), key.clone());
                    todo.push((key, false));
                }
            }
            pending.insert(
                group,
                Unit {
                    module,
                    base,
                    item,
                    links,
                },
            );
        }
        let names = symbols(&units)?;
        let mut selection = Selection::default();
        for unit in units {
            unit.emit(&mut selection, &names, &root)?;
        }
        Ok(selection)
    }
}

pub(super) fn capture(
    documents: &BTreeMap<String, Document>,
    contracts: &BTreeMap<String, Contracts>,
    module: &str,
    name: &str,
) -> Result<Arc<Selection>> {
    Scope {
        documents,
        contracts,
        body: None,
    }
    .visit(module, name)
    .map(Arc::new)
}

pub(super) fn component(
    documents: &BTreeMap<String, Document>,
    body: &Document,
    page: &Policy,
) -> Result<Arc<Selection>> {
    let binding = Contracts::from([(page.name.clone(), page.text.clone())]);
    Scope {
        documents,
        contracts: &BTreeMap::from([(page.module.clone(), binding)]),
        body: Some((&page.module, body)),
    }
    .visit(&page.module, &page.name)
    .map(Arc::new)
}
