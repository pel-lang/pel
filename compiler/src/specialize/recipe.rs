use super::model::Model;
use super::syntax::{Call, Visit};
use super::*;

pub(super) enum Binding {
    Annotation(Type),
    Symbol(String),
    Builtin(Option<Type>),
}

pub(super) struct Render {
    pub target: usize,
    pub name: String,
    pub effects: Effects,
    pub steps: Vec<Binding>,
}

struct Apply<'a> {
    steps: &'a [Binding],
    next: usize,
    pairs: &'a mut parallel::Pairs,
}

impl Visit for Apply<'_> {
    type Value = ();
    fn reserve(&mut self) -> usize {
        let site = self.next;
        self.next += 1;
        site
    }
    fn annotation(&mut self, ty: &mut Type, _: usize) -> Result<()> {
        let i = self.reserve();
        let Some(Binding::Annotation(t)) = self.steps.get(i) else {
            return Err("expected a type substitution".into());
        };
        *ty = *t;
        Ok(())
    }
    fn call(&mut self, index: usize, call: Call<'_>, _: Vec<Self::Value>) -> Result<()> {
        match self.steps.get(index) {
            Some(Binding::Symbol(name)) => {
                call.name.clone_from(name);
                *call.arguments = Arguments::default();
            }
            Some(Binding::Builtin(Some(ty))) => call.arguments.types = vec![*ty],
            Some(Binding::Builtin(None)) if call.name == "parallel" => self.pairs.select(call)?,
            Some(Binding::Builtin(None)) => {}
            _ => return Err("expected a call substitution".into()),
        }
        Ok(())
    }
}

impl Render {
    pub fn apply(&self, f: &mut Function, pairs: &mut parallel::Pairs) -> Result<()> {
        f.name.clone_from(&self.name);
        f.effects = self.effects;
        f.arity = 0;
        let mut pass = Apply {
            steps: &self.steps,
            next: 0,
            pairs,
        };
        pass.function(f)?;
        if pass.next != self.steps.len() {
            return Err("inconsistent specialization plan".into());
        }
        Ok(())
    }
}

pub(crate) struct Book {
    constants: std::sync::Arc<crate::values::Scope>,
    records: Vec<(String, bool)>,
    model: Model,
    instances: Vec<Vec<Render>>,
}

impl Book {
    pub(super) fn new(source: &Program, model: Model, instances: Vec<Vec<Render>>) -> Self {
        let records = model
            .declarations
            .records
            .iter()
            .filter(|r| !matches!(r.access, Representation::Brand { .. }))
            .map(|r| (r.name.clone(), r.arity != 0))
            .collect();
        Self {
            constants: source.constants.clone(),
            records,
            model,
            instances,
        }
    }

    pub fn replay(
        &self,
        text: &str,
        line: usize,
        contract: Option<&str>,
    ) -> Option<Vec<(usize, Function)>> {
        let (mut body, apps) =
            crate::parse::single(text, line, &self.records, &self.constants, contract).ok()?;
        let id = *self.model.declarations.names.get(&body.name)?;
        if types::Header::read(id, &body, &apps) != self.model.declarations.functions[id] {
            return None;
        }
        let previous = self.model.bodies[id].as_ref()?;
        let current = self.model.declarations.plan(id, &apps, &mut body).ok()?;
        if !previous.same(&current) {
            return None;
        }
        self.instances[id]
            .iter()
            .map(|render| {
                let mut concrete = body.clone();
                render
                    .apply(&mut concrete, &mut parallel::Pairs::default())
                    .ok()?;
                Some((render.target, concrete))
            })
            .collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn replay_checks_which_operations_supply_the_effect() {
        let declaration = "fn task[a: fn() with io, b: fn() with io]() with a {}";
        let source =
            format!("{declaration} fn quiet() {{}} fn main() {{ task[fn quiet, fn quiet](); }}");
        let program = crate::parse::parse(&source).unwrap();
        let (_, book) = tracked(&program).unwrap();
        assert!(book.replay(declaration, 1, None).is_some());
        assert!(book
            .replay(&declaration.replace("with a", "with b"), 1, None)
            .is_none());
    }

    #[test]
    fn reuse_requires_the_same_signature_even_for_vacuous_parameters() {
        let declaration = "fn constant[T](x:T)->usize{return 1;}";
        let source = format!("{declaration} pub fn run()->usize{{return constant(2);}}");
        let program = crate::parse::parse(&source).unwrap();
        let (_, book) = tracked(&program).unwrap();
        assert!(book
            .replay(&declaration.replace('1', "2"), 1, None)
            .is_some());
        assert!(book
            .replay(&declaration.replace("[T]", "[T,U]"), 1, None)
            .is_none());
        assert!(book
            .replay(&declaration.replace("usize{", "usize with io {"), 1, None)
            .is_none());
    }
}
