mod arguments;
use crate::flow::data::literal;
use crate::flow::Entry;
use crate::parse::{Function, Kernel};
use arguments::Arguments;

const PROCESS: &str = include_str!("../../../proof/process.thy");

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LinuxEntry {
    size: u32,
    code: [u8; 20],
    pub(crate) arguments: Option<Arguments>,
}

impl LinuxEntry {
    pub fn new(size: u32, start: &[u8]) -> Result<Self, String> {
        if size == 0 || start.len() != 24 || start[20..] != [1, 0, 0, 212] {
            return Err("expected a fixed room and a Linux entry ending in svc #0".into());
        }
        let mut code = [0; 20];
        code.copy_from_slice(&start[..20]);
        Ok(Self {
            size,
            code,
            arguments: Arguments::read(start, size)?,
        })
    }
}

pub(super) fn demand(
    root: &Function,
    kernel: Kernel,
    launch: LinuxEntry,
    claim: &str,
    pay: &str,
) -> Result<String, String> {
    if let Some(args) = launch.arguments {
        args.validate(root, kernel)?;
        return Ok(args.demand(launch, claim, pay));
    }
    if kernel != Kernel::Linux || !Entry::fixed_room(root) {
        return Err("a process proof needs a Linux entry with one fixed byte room".into());
    }
    let policy = PROCESS.split_once("theorem records_bind").unwrap().0;
    let bytes = literal(&launch.code);
    let size = launch.size;
    Ok(format!(
        "{policy}define prologue = {bytes};\ndefine linux_room = {size};\ndefine guaranteed image = {claim} /\\ process {pay} waiting prologue linux_room image;\n"
    ))
}

pub(super) fn proofs(launch: LinuxEntry, pay: &str, root: &Function) -> String {
    if let Some(args) = launch.arguments {
        return args.proofs(launch, pay, root);
    }
    let size = launch.size;
    let at = PROCESS.find("theorem records_bind").unwrap();
    let steps = &PROCESS[at..];
    let lo = size & 65535;
    let hi = size >> 16;
    format!(
        r#"{steps}
theorem prologue_decoded: !h p. aligned p /\ loaded prologue h p ==> installed (Cons (Ext (Movw 1 2 0 1 4096)) (Cons (Movz 1 {lo}) (Cons (Ext (Movw 1 3 1 1 {hi})) (Cons (Ext (Bl 12)) (Cons (Movz 8 94) (Nil)))))) (fetch h) p
proof
  unfold [prologue_def]
  repeat {{ apply load_word {{ compute [understood_def, names18_def, names18_in_def, names18_at_def, decode_def, reg_def, sext_def, word_def] }} }}
  intro; apply load_nil >> assumption
qed

theorem processes: !image.
  conforms_events {pay} waiting 0 legal reply linux_answer admitted expected image ==>
  process {pay} waiting prologue linux_room image
proof
  intro; unfold [linux_room_def, process_def]; intro
  have entry "admitted R W (launched r {size}) h"
    {{ unfold [admitted_def]; simp [launched_def, UPDATE_def]
       conjs >> {{ assumption | {{ apply from_zero_range "h" "268435456" "{size}" >> {{ assumption | arith }} }} |
         {{ unfold [ordinary_def]; split {{ simp [WORD_def] }} {{ intro; simp }} }} }} }}
  split {{ assumption }}
  have start "aligned 4198400" {{ unfold [aligned_def]; exists "1049600"; simp }}
  note words prologue_decoded "h" "4198400"
  have ready "installed (Cons (Ext (Movw 1 2 0 1 4096)) (Cons (Movz 1 {lo}) (Cons (Ext (Movw 1 3 1 1 {hi})) (Cons (Ext (Bl 12)) (Cons (Movz 8 94) Nil))))) (fetch h) 4198400"
    {{ apply words; split >> assumption }}
  unfold_at ready [installed_def]
  apply records_steps "Mach (launched r {size}) z c 4198424 h nf vf"
  {{ apply launch_call "{lo}" "{hi}" {{ simp [ains_def, afield_def, WORD_def, pow2_num] }} {{ assumption }} {{ assumption }} {{ assumption }} {{ assumption }} }}
  apply records_bind "expected (launched r {size}) h"
  {{ unfold_at h1 [conforms_events_def]; apply h1
    {{ unfold [aligned_def]; exists "1049606"; simp }}
    {{ assumption }}
    {{ arith [WORD_def] }}
    {{ simp [launched_def, UPDATE_def, WORD_def] }}
    {{ unfold_at h6 [untouched_def]; unfold [untouched_def]; intro; apply h6 "q" {{ arith }} {{ assumption }} {{ assumption }} }}
    {{ left; simp [launched_def, UPDATE_def] }}
    {{ assumption }} }}
  {{ intro; apply process_depart >> assumption }}
qed
"#
    )
}
