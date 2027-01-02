pub mod arm64;
mod calling;
pub mod contracts;
pub mod ir;
mod layout;
mod lex;
pub mod linux;
mod lower;
pub mod object;
mod origins;
pub mod parse;
pub mod proposal;
pub mod range;
mod regions;
mod specialize;
pub mod storage;
pub mod tree;
mod values;
pub mod workspace;

pub fn build(text: &str) -> Result<ir::Module, String> {
    build_with(text, &[])
}

pub fn build_with(text: &str, interfaces: &[&str]) -> Result<ir::Module, String> {
    compile(text, interfaces, false)
}

fn parse_bound(text: &str, interfaces: &[&str], claims: &[&str]) -> Result<tree::Program, String> {
    let mut program = parse::implementing(text, claims)?;
    for &policy in interfaces {
        program.functions.push(contracts::import(policy)?);
    }
    Ok(program)
}

pub fn compile(text: &str, interfaces: &[&str], share_brands: bool) -> Result<ir::Module, String> {
    implement(text, interfaces, &[], share_brands)
}

pub fn implement(
    text: &str,
    interfaces: &[&str],
    claims: &[&str],
    share_brands: bool,
) -> Result<ir::Module, String> {
    let mut program = parse_bound(text, interfaces, claims)?;
    let (typed, branded_values) = check(&program)?;
    if !share_brands || !collapse_brands(&mut program, branded_values) {
        return Ok(typed);
    }
    drop(typed);
    check(&program).map(|(typed, _)| typed)
}

fn collapse_brands(program: &mut tree::Program, branded_values: bool) -> bool {
    use tree::Representation::Brand;
    if branded_values {
        return false;
    }
    let mut sites = program
        .records
        .iter()
        .enumerate()
        .filter_map(|(id, row)| matches!(row.representation, Brand { .. }).then_some(id));
    let Some(common) = sites.next() else {
        return false;
    };
    if sites.next().is_none() {
        return false;
    }
    for use_site in &mut program.uses {
        if matches!(
            program.records[use_site.record].representation,
            Brand { .. }
        ) {
            use_site.record = common;
        }
    }
    program.records[common].name = "brand".into();
    program.records[common].representation = Brand { owner: None };
    true
}

fn check(program: &tree::Program) -> Result<(ir::Module, bool), String> {
    let concrete = specialize::resolve(program)?;
    let mut module = lower::lower(&concrete)?;
    origins::connect(&mut module)?;
    regions::check(&mut module)?;
    Ok((module, concrete.branded_values))
}
