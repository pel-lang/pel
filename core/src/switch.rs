const SWITCHES: [(&str, &str); 9] = [
    ("PEL_DISPATCH", "1"),
    ("PEL_JUMP", "1"),
    ("PEL_FIND", "1"),
    ("PEL_BLOCKS", "1"),
    ("PEL_PLAIN", "1"),
    ("PEL_TRIAL", "0"),
    ("PEL_SCALE", "0"),
    ("PEL_LANE_SCALE", "0"),
    ("PEL_MEMORY_GB", ""),
];

fn seen(name: &str, usual: &str) -> String {
    std::env::var(name).unwrap_or_else(|_| usual.into())
}

fn read(name: &str) -> String {
    let row = SWITCHES.iter().find(|row| row.0 == name);
    let (name, usual) = row.expect("a switch stands in the list");
    seen(name, usual)
}

pub fn on(name: &str) -> bool {
    read(name) != "0"
}

pub fn number(name: &str) -> usize {
    read(name).parse().unwrap_or(1)
}

pub fn early() -> bool {
    std::env::var_os("PEL_EARLY").is_some()
}

pub fn changed() -> Vec<String> {
    let rows = SWITCHES
        .iter()
        .map(|(name, usual)| (name, usual, seen(name, usual)));
    rows.filter(|(_, usual, now)| now != *usual)
        .map(|(name, _, now)| format!("{name}={now}"))
        .collect()
}

pub fn told() -> String {
    let rows = SWITCHES.iter();
    rows.map(|(name, usual)| format!("{name}\t{usual}\t{}\n", seen(name, usual)))
        .collect()
}

#[cfg(test)]
mod tests {
    use std::path::Path;

    fn sources(folder: &Path, out: &mut Vec<String>) {
        for entry in std::fs::read_dir(folder).unwrap() {
            let path = entry.unwrap().path();
            match path.is_dir() {
                true => sources(&path, out),
                false if path.ends_with("switch.rs") => {}
                false => out.push(std::fs::read_to_string(&path).unwrap()),
            }
        }
    }

    #[test]
    fn switches_are_read_in_one_place() {
        let mut texts = vec![];
        sources(
            &Path::new(env!("CARGO_MANIFEST_DIR")).join("src"),
            &mut texts,
        );
        for text in &texts {
            for (at, _) in text.match_indices("env::var") {
                assert!(text[at..].starts_with("env::var(\"PEL_WORKERS\")"));
            }
            let all = ["switch::on(\"", "switch::number(\""];
            for (at, _) in all.iter().flat_map(|word| text.match_indices(word)) {
                let name = text[at..].split('"').nth(1).unwrap();
                assert!(super::SWITCHES.iter().any(|row| row.0 == name), "{name}");
            }
        }
        assert!(texts.iter().any(|text| text.contains("switch::on(")));
    }
}
