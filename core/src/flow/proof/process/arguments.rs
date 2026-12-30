use super::{LinuxEntry, PROCESS};
use crate::arm::{bytes, Insn, FRAME};
use crate::flow::data::literal;
use crate::model::{Access, Size, Unit};
use crate::module::rename;
use crate::parse::{Function, Kernel};
use std::collections::HashMap;
use std::fmt::Write;

const ARGV: &str = include_str!("../../../../proof/argv.thy");
const ENTRY: &str = include_str!("../../../../proof/entry_arguments.thy");

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Arguments([u32; 3]);

impl LinuxEntry {
    pub fn startup(rooms: &[u32]) -> Result<Vec<u8>, String> {
        if rooms.len() > 3 || rooms.contains(&0) {
            return Err("expected up to three positive byte room sizes".into());
        }
        let mut sizes = [0; 3];
        sizes[..rooms.len()].copy_from_slice(rooms);
        if sizes.iter().map(|n| u64::from(*n)).sum::<u64>() > u64::from(u32::MAX) {
            return Err("the fixed byte rooms together must fit in 4294967295 bytes".into());
        }
        let mut image = Vec::new();
        for word in [
            0x14000003, sizes[0], sizes[1], 0x94000003, 0xd2800bc8, 0xd4000001,
        ] {
            image.extend(word.to_le_bytes());
        }
        image.extend(bytes(&Arguments(sizes).code()));
        Ok(image)
    }
}

impl Arguments {
    pub(super) fn read(start: &[u8], size: u32) -> Result<Option<Self>, String> {
        if start[..4] != 0x14000003u32.to_le_bytes() {
            return Ok(None);
        }
        let a = u32::from_le_bytes(start[4..8].try_into().unwrap());
        let b = u32::from_le_bytes(start[8..12].try_into().unwrap());
        if (a == 0 && (size != 1 || b != 0))
            || a > size
            || b > size - a
            || (b == 0 && a != 0 && a != size)
        {
            return Err("the argument entry has inconsistent fixed room sizes".into());
        }
        Ok(Some(Self([a, b, if b == 0 { 0 } else { size - a - b }])))
    }

    fn code(self) -> Vec<Insn> {
        use Insn::*;
        let mut code = vec![
            Recall(10, FRAME),
            Recall(0, FRAME + 1),
            Movz(1, 0),
            Empty(10, 36),
            Near(11, 0),
            Fetch(1, 11, 10, Size::Double),
            Movz(12, 0),
            Load(13, 1, 12, Size::Byte),
            Addi(1, 1, 1),
            Empty(13, 8),
            Back(12),
            Sub(1, 1, 0),
            Movz(2, 0),
            Movk(2, 1, 4096),
        ];
        for (slot, n) in [3, 5, 7].into_iter().zip(self.0) {
            if slot > 3 {
                code.push(Add(slot - 1, slot - 3, slot - 2));
            }
            code.push(Movz(slot, n as u16));
            code.push(Movk(slot, 1, (n >> 16) as u16));
        }
        code
    }

    fn rooms(self) -> usize {
        self.0.into_iter().take_while(|n| *n != 0).count()
    }

    pub(crate) fn validate(self, root: &Function, kernel: Kernel) -> Result<(), String> {
        let sig = &root.signature;
        if kernel != Kernel::Linux
            || root.result != crate::model::Width::Word
            || !root.others.is_empty()
            || !sig.scalars.is_empty()
            || sig.real().count() != 1 + self.rooms()
            || sig.real().enumerate().any(|(k, room)| {
                room.region.0 != 2 * k
                    || room.known
                    || room.crew
                    || room.unit != Unit::BYTE
                    || room.access != if k == 0 { Access::Read } else { Access::Write }
            })
        {
            return Err(
                "the Linux argument entry needs &[u8] followed by the selected mutable byte rooms"
                    .into(),
            );
        }
        Ok(())
    }

    pub(crate) fn request(self, request: &str) -> String {
        let decoder = literal(&bytes(&self.code()));
        format!("define argv_decoder = {decoder};\ndefine application image = {request};\ndefine request image = ?tail. image = join argv_decoder tail /\\ application tail;\n")
    }

    pub(crate) fn wrap(self, proof: &mut String) {
        let names = HashMap::from([
            ("body", "application_body".into()),
            ("request", "application".into()),
            ("exact_image", "application_exact".into()),
        ]);
        *proof = rename(&names, proof);
        proof.push_str(
            r#"
compute body = join argv_decoder application_body [argv_decoder_def,application_body_def,join_def];

theorem exact_image: request body
proof
  unfold [request_def]; exists "application_body"; split
  { simp [body_def,argv_decoder_def,application_body_def,join_def] }
  { apply application_exact }
qed
"#,
        );
    }

    pub(crate) fn image(self, tail: Vec<u8>) -> Vec<u8> {
        let mut image = bytes(&self.code());
        image.extend(tail);
        image
    }

    pub(crate) fn listing(self) -> String {
        self.code().into_iter().map(|op| op.term() + "\n").collect()
    }
}

impl Arguments {
    pub(crate) fn demand(self, launch: LinuxEntry, claim: &str, pay: &str) -> String {
        let prefix = PROCESS.split_once("define departing").unwrap().1;
        let departure = prefix.split_once("define process pay").unwrap().0;
        let stack = ARGV.split_once("define argv_loop").unwrap().0;
        let mut registers = String::new();
        let mut base = 0x10000000u64;
        for (k, n) in self.0.into_iter().enumerate().take(self.rooms()) {
            write!(
                registers,
                " /\\ u {} = {base} /\\ u {} = {n}",
                2 * k + 2,
                2 * k + 3
            )
            .unwrap();
            base += u64::from(n);
        }
        let policy = ENTRY.split_once("theorem argv_link").unwrap().0;
        let bytes = literal(&launch.code);
        let size = launch.size;
        let claim = claim.strip_suffix(" image").unwrap();
        format!(
            r#"{stack}define departing{departure}define prologue = {bytes};
define linux_room = {size};
define arguments_at (u:num -> num) sp k b = argv_pair u sp k b{registers};

{policy}define guaranteed image = ?tail. image = join argv_decoder tail /\
  {claim} tail /\ argv_process {pay} waiting prologue linux_room tail;
"#
        )
    }

    pub(crate) fn proofs(self, launch: LinuxEntry, pay: &str, root: &Function) -> String {
        let records = &PROCESS[PROCESS.find("theorem records_bind").unwrap()
            ..PROCESS.find("theorem process_depart").unwrap()];
        let zeros = &PROCESS[PROCESS.find("theorem from_zero_range").unwrap()
            ..PROCESS.find("theorem launch_call").unwrap()];
        let scan = &ARGV[ARGV.find("define argv_loop").unwrap()..];
        let code = self.code();
        let mut list = "Nil".to_string();
        for instruction in code.iter().rev() {
            list = format!("(Cons ({}) {list})", instruction.term());
        }
        let loads = code
            .iter()
            .enumerate()
            .skip(12)
            .map(|(i, op)| format!("fetch h {} = {}", 4198424 + 4 * i, op.term()))
            .collect::<Vec<_>>()
            .join(" /\\ ");
        let frame = match root.signature.write_set() {
            Some(set) => format!(
                r#"apply argv_subframe "{set}" {{ assumption }}; unfold_at h3 [arguments_at_def]; unfold [byte_in_def]; intro; close"#
            ),
            None => {
                r#"have same "m = h" { assumption }; rewrite [same]; unfold [framed_def]; simp"#
                    .into()
            }
        };
        let mut registers = "r".to_string();
        let mut materialize = String::new();
        let mut at = 4198472;
        let mut base = 0x10000000u64;
        for (k, n) in self.0.into_iter().enumerate() {
            for (reg, value) in [(2 * k + 2, base), (2 * k + 3, u64::from(n))] {
                registers = format!("UPDATE ({registers}) {reg} {value}");
                if reg == 4 || reg == 6 {
                    writeln!(materialize,r#"    apply argv_add "{reg}" "{}" "{}" "{value}" "{}" {{ assumption }} {{ simp [WADD_def,WORD_def] }} {{ simp [WADD_def,WORD_def,UPDATE_def] }}"#,reg-2,reg-1,at+4).unwrap();
                    at += 4;
                } else {
                    writeln!(materialize,r#"    apply argv_put "{reg}" "{}" "{}" "{value}" "{}" "{}" {{ assumption }} {{ simp [WADD_def,WORD_def] }} {{ assumption }} {{ simp [WADD_def,WORD_def] }} {{ simp [ains_def,afield_def,WORD_def,pow2_num] }} {{ simp }}"#,value&65535,value>>16,at+4,at+8).unwrap();
                    at += 8;
                }
            }
            base += u64::from(n);
        }
        let entry = &ENTRY[ENTRY.find("theorem argv_link").unwrap()..];
        let entry = entry
            .replace("@rooms", &loads)
            .replace("@list", &list)
            .replace("@registers", &registers)
            .replace("@materialize", &materialize)
            .replace("@frame", &frame)
            .replace("@size", &launch.size.to_string())
            .replace("@pay", pay);
        format!("{records}{zeros}{scan}{entry}")
    }
}

impl crate::flow::Goal {
    pub(crate) fn launch(self, unit: &mut crate::flow::Unit) {
        if let Self::Process(entry) | Self::Prefixes(Some(entry)) = self {
            if let Some(args) = entry.arguments {
                unit.image = args.image(std::mem::take(&mut unit.image));
                unit.listing.insert_str(0, &args.listing());
            }
        }
    }
}
