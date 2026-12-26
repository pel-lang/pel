use crate::contract::Abi;
use crate::narrow::Narrow;
use crate::{arm, evidence, model, parse};
use std::collections::HashMap;

pub struct Program {
    entry: model::Model,
    imports: Vec<model::Model>,
    front: Vec<arm::Insn>,
}

impl Program {
    pub fn parse(leaf: &str, callers: &[&str]) -> Result<Self, String> {
        if callers.len() > 8 {
            return Err("expected at most eight callers".into());
        }
        let mut imports = Vec::new();
        let mut previous = parse::traversal(leaf)?;
        let front = Narrow::of(&previous)?.map_or_else(Vec::new, |n| n.code());
        let mut entry = model::elaborate(&previous)?;
        for text in callers {
            let import = model::declare(&previous)?;
            let function = outermost(text, &import)?;
            if imports
                .iter()
                .any(|m: &model::Model| m.name == function.name)
            {
                return Err("repeated function name".into());
            }
            imports.push(entry);
            entry = consumer(&function, &import)?;
            previous = function;
        }
        Ok(Self {
            entry,
            imports,
            front,
        })
    }
    pub fn compile(&self) -> Result<Vec<arm::Insn>, String> {
        self.lower(arm::compile)
    }

    pub fn scalar(&self) -> Result<Vec<arm::Insn>, String> {
        self.lower(arm::scalar)
    }

    fn lower(
        &self,
        emit: fn(&model::Model) -> Result<Vec<arm::Insn>, String>,
    ) -> Result<Vec<arm::Insn>, String> {
        let mut code = Vec::new();
        for next in std::iter::once(&self.entry).chain(self.imports.iter().rev()) {
            code.push(emit(next)?);
        }
        let last = code.len() - 1;
        code.insert(last, self.front.clone());
        let code = code.concat();
        Ok(code)
    }

    pub fn evaluate_in(
        &self,
        memory: &mut [u8],
        ranges: &[std::ops::Range<usize>],
        args: &[u64],
    ) -> Result<u64, String> {
        self.entry
            .evaluate_with(memory, ranges, args, &self.imports)
    }
}

fn outermost(text: &str, import: &model::Declaration) -> Result<parse::Function, String> {
    let function = parse::caller(text, import)?;
    if Narrow::of(&function)?.is_some() {
        return Err("a separately proved caller takes its numbers as usize".into());
    }
    Ok(function)
}

fn consumer(
    function: &parse::Function,
    import: &model::Declaration,
) -> Result<model::Model, String> {
    let model = model::using(function, Some(import))?;
    if !model.effect.calls() {
        return Err("expected a call to the declared function".into());
    }
    Ok(model)
}

pub struct Layer {
    pub interface: String,
    pub image: Vec<u8>,
    pub policy: String,
    pub proof: String,
    pub assembly: String,
    pub origins: String,
    pub saved: u8,
}

fn symbol(name: &str, level: usize) -> String {
    if level == 0 {
        return name.into();
    }
    match name {
        "policy" => format!("policy{level}"),
        "body" => format!("front{level}"),
        "transforms" => format!("transforms{level}"),
        _ => format!("layer{level}_{name}"),
    }
}

pub(crate) fn declared(text: &str) -> impl Iterator<Item = &str> {
    text.lines().filter_map(|line| {
        let mut fields = line.split_whitespace();
        match fields.next() {
            Some("define" | "theorem" | "compute" | "inductive") => {
                fields.next().map(|name| name.trim_end_matches(':'))
            }
            _ => None,
        }
    })
}

fn stem(token: &str) -> &str {
    let rule = token.trim_end_matches(|c: char| c.is_ascii_digit());
    if let Some(base) = rule.strip_suffix("_rule").filter(|_| rule != token) {
        return base;
    }
    ["_def", "_induct"]
        .iter()
        .find_map(|end| token.strip_suffix(end))
        .unwrap_or(token)
}

pub(crate) fn rename(bindings: &HashMap<&str, String>, input: &str) -> String {
    let mut output = String::new();
    let separator = |c: char| !c.is_ascii_alphanumeric() && c != '_';
    let mut rest = input;
    while let Some(first) = rest.find(|c| !separator(c)) {
        output.push_str(&rest[..first]);
        rest = &rest[first..];
        let last = rest.find(separator).unwrap_or(rest.len());
        let token = &rest[..last];
        let base = stem(token);
        if let Some(id) = bindings.get(token) {
            output.push_str(id);
        } else if let Some(id) = bindings.get(base) {
            output.push_str(id);
            output.push_str(&token[base.len()..]);
        } else {
            output.push_str(token);
        }
        rest = &rest[last..];
    }
    output.push_str(rest);
    output
}

fn scope(
    level: usize,
    end: &str,
    definition: &str,
    proof: &str,
) -> Result<(String, String), String> {
    if !(1..=8).contains(&level) {
        return Err("expected one to eight callers".into());
    }
    let mut bindings = HashMap::new();
    for name in declared(definition).chain(declared(proof)) {
        bindings.insert(name, symbol(name, level));
    }
    for (local, previous) in [
        ("import_outer", "policy"),
        ("import_asked", "asked"),
        ("import_wanted", "wanted"),
        ("import_callable", "callable"),
    ] {
        bindings.insert(local, symbol(previous, level - 1));
    }
    for (local, previous) in [
        ("import_input", "asked"),
        ("import_law", "wanted"),
        ("import_policy", "policy"),
    ] {
        bindings.insert(local, symbol(previous, level - 1) + end);
    }
    Ok((rename(&bindings, definition), rename(&bindings, proof)))
}

pub fn contract(level: usize, source: &str, saved: &str) -> Result<String, String> {
    let abi = Abi::from(saved)?;
    let (policy, _) = crate::declaration(source)?.declare_interface(false, abi, false)?;
    Ok(scope(level, "", &policy, "")?.0)
}

fn assembly(level: usize) -> String {
    let mut chain = "body".to_string();
    for i in 1..=level {
        chain = format!("join front{i} ({chain})");
    }
    let use_target = if level == 1 {
        "apply applies".to_string()
    } else {
        let previous = level - 1;
        format!(
            "note target assembled{previous}; unfold_at target [image{previous}_def]; assumption"
        )
    };
    format!(
        r#"define image{level} = {chain};
theorem assembled{level}: policy{level} image{level}
proof
  unfold [image{level}_def]; apply transforms{level}; {use_target}
qed
"#
    )
}

pub fn caller(
    level: usize,
    src: &str,
    dependency: &str,
    saved: &str,
    outer: bool,
) -> Result<Layer, String> {
    let target = Abi::from(saved)?;
    let import = crate::declaration(dependency)?;
    let narrow = Narrow::arguments(&import.signature, false);
    let end = narrow.as_ref().map_or("", |_| "_low");
    let restrict = narrow.map_or_else(String::new, |n| n.restrict(target.preserved()));
    let (given, step) = match end {
        "" => ("import_policy", "; assumption"),
        _ => ("import_outer", " { apply restrict; assumption }"),
    };
    let function = outermost(src, &import)?;
    let model = consumer(&function, &import)?;
    if target == Abi::Caller && model.effect.resumes() {
        return Err(format!(
            "'{}' binds a call itself, so a call to it cannot be bound with let",
            import.name
        ));
    }
    let abi = if outer || target == Abi::Caller || model.effect.resumes() {
        Abi::Caller
    } else {
        Abi::Leaf
    };
    let (policy, instance) = model::declare(&function)?.declare_interface(true, abi, false)?;
    let reference = model.for_abi(abi, Some(&import))?;
    let code = arm::compile(&model)?;
    let image = arm::bytes(&code);
    let instructions = evidence::generate(
        &arm::inspect(&image)?,
        &model.signature,
        Some(evidence::Target {
            abi: target,
            keep: abi,
            slots: import.signature.slots(),
        }),
    )?;
    let proof = [
        reference.reference,
        reference.demands,
        reference.proof,
        instructions,
        instance.unwrap(),
        restrict,
        format!(
            r#"theorem transforms: !target. {given} target ==> policy (join body target)
proof
  intro; apply instance
  note facts source_valid
  unfold_at facts [definition_ok_def, offered_def]
  have offers "!image. request image ==> guaranteed image" {{ assumption }}
  apply offers; apply dispatch{step}
qed
"#
        ),
    ]
    .join("\n");
    let (policy, proof) = scope(level, end, &policy, &proof)?;
    Ok(Layer {
        interface: function.interface,
        image,
        policy,
        proof,
        assembly: assembly(level),
        origins: reference.origins,
        saved: abi.preserved(),
    })
}
