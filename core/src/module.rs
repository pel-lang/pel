use crate::contract::Abi;
use crate::{arm, evidence, model, parse};
use std::collections::HashMap;

pub struct Program {
    entry: model::Model,
    imports: Vec<model::Model>,
}

impl Program {
    pub fn parse(leaf: &str, callers: &[&str]) -> Result<Self, String> {
        if callers.len() > 8 {
            return Err("expected at most eight callers".into());
        }
        let mut imports = Vec::new();
        let mut previous = parse::parse(leaf)?;
        let mut entry = model::elaborate(&previous)?;
        for text in callers {
            let import = model::declare(&previous)?;
            let function = parse::parse(text)?;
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
        Ok(Self { entry, imports })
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
        let mut code = emit(&self.entry)?;
        for next in self.imports.iter().rev() {
            code.extend(emit(next)?);
        }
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

fn consumer(
    function: &parse::Function,
    import: &model::Declaration,
) -> Result<model::Model, String> {
    let model = model::using(function, Some(import))?;
    if !has_call(&model.effect) {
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

fn scope(level: usize, definition: &str, proof: &str) -> Result<(String, String), String> {
    if !(1..=8).contains(&level) {
        return Err("expected one to eight callers".into());
    }
    let mut bindings = HashMap::new();
    for line in definition.lines().chain(proof.lines()) {
        let mut fields = line.split_whitespace();
        if let Some("define" | "theorem" | "compute") = fields.next() {
            let name = fields
                .next()
                .ok_or("missing proof identifier")?
                .trim_end_matches(':');
            bindings.insert(name, symbol(name, level));
        }
    }
    for (local, previous) in [
        ("import_input", "asked"),
        ("import_law", "wanted"),
        ("import_policy", "policy"),
    ] {
        bindings.insert(local, symbol(previous, level - 1));
    }
    let map = |input: &str| {
        let mut output = String::new();
        let separator = |c: char| !c.is_ascii_alphanumeric() && c != '_';
        let mut rest = input;
        while let Some(first) = rest.find(|c| !separator(c)) {
            output.push_str(&rest[..first]);
            rest = &rest[first..];
            let last = rest.find(separator).unwrap_or(rest.len());
            let token = &rest[..last];
            let base = token.strip_suffix("_def").unwrap_or(token);
            if let Some(id) = bindings.get(base) {
                output.push_str(id);
                output.push_str(&token[base.len()..]);
            } else {
                output.push_str(token);
            }
            rest = &rest[last..];
        }
        output.push_str(rest);
        output
    };
    Ok((map(definition), map(proof)))
}

pub fn contract(level: usize, source: &str) -> Result<String, String> {
    let (policy, _) = crate::declaration(source)?.declare_interface(false, Abi::Caller)?;
    Ok(scope(level, &policy, "")?.0)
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

pub fn caller(level: usize, src: &str, dependency: &str) -> Result<Layer, String> {
    let import = crate::declaration(dependency)?;
    let function = parse::parse(src)?;
    let model = consumer(&function, &import)?;
    let (policy, instance) = model::declare(&function)?.declare_interface(true, Abi::Caller)?;
    let reference = model.for_abi(Abi::Caller, Some(&import))?;
    let code = arm::compile(&model)?;
    let image = arm::bytes(&code);
    let instructions = evidence::generate(
        &arm::inspect(&image)?,
        &model.signature,
        Some((
            if level == 1 { Abi::Leaf } else { Abi::Caller },
            import.signature.slots(),
        )),
    )?;
    let proof = [
        reference.reference,
        reference.demands,
        reference.proof,
        instructions,
        instance.unwrap(),
        r#"theorem transforms: !target. import_policy target ==> policy (join body target)
proof
  intro; apply instance
  note facts source_valid
  unfold_at facts [definition_ok_def, offered_def]
  have offers "!image. request image ==> guaranteed image" { assumption }
  apply offers; apply dispatch; assumption
qed
"#
        .into(),
    ]
    .join("\n");
    let (policy, proof) = scope(level, &policy, &proof)?;
    Ok(Layer {
        interface: function.interface,
        image,
        policy,
        proof,
        assembly: assembly(level),
        origins: reference.origins,
    })
}

fn has_call(effect: &model::Outcome) -> bool {
    match effect {
        model::Outcome::Tail(_) | model::Outcome::Resume(..) => true,
        model::Outcome::Case(_, a, b) => has_call(a) || has_call(b),
        _ => false,
    }
}
