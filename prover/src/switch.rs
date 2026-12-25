const SWITCHES: [&str; 84] = [
    "PEL_ADMIT",
    "PEL_ALT_DEAD",
    "PEL_ALT_DEBUG",
    "PEL_ALT_FULL",
    "PEL_ALT_KEEP",
    "PEL_ALT_WHY",
    "PEL_ARITH_MEMO",
    "PEL_AUTO",
    "PEL_BRIEF_LOG",
    "PEL_BYTES",
    "PEL_CERT_DEBUG",
    "PEL_CERT_TOP",
    "PEL_CHECK_READS",
    "PEL_CLAUSE_LOG",
    "PEL_CLAUSE_TIMES",
    "PEL_CLOSE_DEBUG",
    "PEL_CLOSE_DUMP",
    "PEL_CLOSE_FUEL",
    "PEL_CLOSE_STATS",
    "PEL_COMPUTE",
    "PEL_COMPUTE_DEBUG",
    "PEL_COUNT",
    "PEL_DECIDE_DEBUG",
    "PEL_DIRECT_DEBUG",
    "PEL_DR_DEBUG",
    "PEL_DR_DUMP",
    "PEL_DR_NO",
    "PEL_DR_RET",
    "PEL_DR_TRY",
    "PEL_DUMP",
    "PEL_EDIT_CHAIN",
    "PEL_EDIT_CODEMAP",
    "PEL_EDIT_LOOPS",
    "PEL_FAST",
    "PEL_FOCUS",
    "PEL_FRESH",
    "PEL_FURTHEST",
    "PEL_GIVEN",
    "PEL_GIVEN_CHECK",
    "PEL_GIVEN_REUSE",
    "PEL_GIVEN_SECS",
    "PEL_GIVEN_STEPS",
    "PEL_GLANCE",
    "PEL_GOALS",
    "PEL_GOAL_AT",
    "PEL_JOIN_LABEL",
    "PEL_LABEL_CERT",
    "PEL_LABEL_COMPACT",
    "PEL_LABEL_DUMP",
    "PEL_LABEL_GIVEN",
    "PEL_LABEL_RECORD",
    "PEL_LABEL_SECS",
    "PEL_LABEL_STEPS",
    "PEL_LEAK_DEBUG",
    "PEL_MEM",
    "PEL_MEMORY_GB",
    "PEL_MEMO_MB",
    "PEL_NUMBERS",
    "PEL_OPEN_RULES",
    "PEL_PLACES",
    "PEL_PROBE",
    "PEL_PROBE_AT",
    "PEL_PROFILE",
    "PEL_REFLECT_FUEL",
    "PEL_REG_CACHE",
    "PEL_RUNG_LOG",
    "PEL_SHADOW",
    "PEL_SHADOW_DUMP",
    "PEL_SHOW",
    "PEL_SKIP_FAILED",
    "PEL_STATS",
    "PEL_STATS_ALL",
    "PEL_STEPS_LOG",
    "PEL_SX_CASE",
    "PEL_SX_TRACE",
    "PEL_TAC_START",
    "PEL_TAC_TRACE",
    "PEL_TRACE",
    "PEL_TRIED",
    "PEL_TRY_ORDER",
    "PEL_USE_DEBUG",
    "PEL_WASTE",
    "PEL_WAYS_LOG",
    "PEL_X",
];

pub fn told() -> String {
    let rows = SWITCHES.iter();
    rows.map(|name| format!("{name}\t\t{}\n", std::env::var(name).unwrap_or_default()))
        .collect()
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;
    use std::path::Path;

    fn read(folder: &Path, out: &mut BTreeSet<String>) {
        for entry in std::fs::read_dir(folder).unwrap() {
            let path = entry.unwrap().path();
            if path.is_dir() {
                read(&path, out);
            } else if !path.ends_with("switch.rs") {
                let text = std::fs::read_to_string(&path).unwrap();
                let named = |c: char| c.is_ascii_uppercase() || c.is_ascii_digit() || c == '_';
                let words = text.match_indices("PEL_").map(|(at, _)| &text[at..]);
                out.extend(words.map(|w| w.split(|c| !named(c)).next().unwrap().into()));
            }
        }
    }

    #[test]
    fn every_switch_that_is_read_is_in_the_list() {
        let mut found = BTreeSet::new();
        let root = Path::new(env!("CARGO_MANIFEST_DIR"));
        read(&root.join("src"), &mut found);
        read(&root.join("../hol/src"), &mut found);
        assert_eq!(found, super::SWITCHES.iter().map(|&name| name.into()).collect());
    }
}
