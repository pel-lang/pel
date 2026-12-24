pub const MARK: &str = "//= ";

pub struct Places<'a>(Vec<(usize, usize, &'a str)>);

pub fn excerpt(text: &str, line: usize) -> String {
    let found = line.checked_sub(1).and_then(|at| text.lines().nth(at));
    let found = found.unwrap_or_default().trim();
    let short = found.chars().take(100).collect::<String>();
    match short.len() < found.len() {
        true => format!("`{short} ..`"),
        false => format!("`{short}`"),
    }
}

pub fn placed(texts: &[String], e: String) -> String {
    if e.starts_with("line ") {
        return e;
    }
    let read = |text: &String| super::parse(text).or_else(|_| super::declaration(text));
    let found = texts.iter().find_map(|text| read(text).ok());
    let first = |text: &String| super::scan(text).ok()?.first().map(|t| t.0);
    let line = found
        .map(|f| f.line)
        .or_else(|| texts.iter().find_map(first));
    line.map_or(e.clone(), |line| format!("line {line}: {e}"))
}

impl<'a> Places<'a> {
    pub fn of(text: &'a str) -> Self {
        let lines = text.lines().enumerate();
        let marks = lines.filter_map(|(at, line)| {
            let (number, name) = line.strip_prefix(MARK)?.split_once(' ')?;
            Some((at + 2, number.parse().ok()?, name))
        });
        Self(marks.collect())
    }

    pub fn line(&self, at: usize) -> String {
        let after = self.0.partition_point(|mark| mark.0 <= at);
        let Some(&(from, own, name)) = after.checked_sub(1).map(|k| &self.0[k]) else {
            return at.to_string();
        };
        match (own + at - from, name) {
            (line, ".") => line.to_string(),
            (line, name) => format!("{line} of {name}.pel"),
        }
    }

    pub fn told(&self, text: &str) -> String {
        let mut out = String::with_capacity(text.len());
        let mut rest = text;
        while let Some(at) = rest.find("line ").filter(|_| !self.0.is_empty()) {
            let (before, tail) = rest.split_at(at + 5);
            out.push_str(before);
            let size = tail.bytes().take_while(u8::is_ascii_digit).count();
            match tail[..size].parse() {
                Ok(line) => out.push_str(&self.line(line)),
                Err(_) => out.push_str(&tail[..size]),
            }
            rest = &tail[size..];
        }
        out + rest
    }

    pub fn table(&self, text: &str, mark: char, column: usize) -> String {
        if self.0.is_empty() {
            return text.into();
        }
        let row = |row: &str| {
            let cells = row.split(mark).enumerate().map(|(k, cell)| {
                let line = cell.parse().ok().filter(|_| k == column);
                line.map_or_else(|| self.told(cell), |n| self.line(n))
            });
            cells.collect::<Vec<_>>().join(&mark.to_string()) + "\n"
        };
        text.lines().map(row).collect()
    }
}
