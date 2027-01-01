use super::membership;

fn linear(rows: &[(u8, u8)], value: &str) -> Option<String> {
    let &(x, y) = rows.first()?;
    let slope = rows.get(1).map_or(1, |&(a, b)| {
        (i32::from(b) - i32::from(y)) / (i32::from(a) - i32::from(x))
    });
    let offset = i32::from(y) - slope * i32::from(x);
    if !rows
        .iter()
        .all(|&(a, b)| slope * i32::from(a) + offset == i32::from(b))
    {
        return None;
    }
    let term = match slope.abs() {
        0 => return Some(offset.to_string()),
        1 => value.to_string(),
        k => format!("{value} * {k}"),
    };
    Some(match (slope, offset) {
        (..0, _) => format!("{offset} - {term}"),
        (_, 0) => term,
        (_, 1..) => format!("{term} + {offset}"),
        _ => format!("{term} - {}", -offset),
    })
}

fn expression(rows: &[(u8, u8)], value: &str) -> Option<String> {
    let Some(&(input, output)) = rows.first() else {
        return Some(value.to_string());
    };
    if let Some(formula) = linear(rows, value) {
        return Some(formula);
    }
    let set = rows.iter().fold(0, |mask, &(x, y)| mask | (y & !x));
    if rows.iter().all(|&(x, y)| x | set == y) {
        return Some(format!("({value} | {set})"));
    }
    let clear = rows.iter().fold(0, |mask, &(x, y)| mask | (x & !y));
    if rows.iter().all(|&(x, y)| x & !clear == y) {
        return Some(format!("({value} & {})", !clear));
    }
    let flip = input ^ output;
    rows.iter()
        .all(|&(x, y)| x ^ flip == y)
        .then(|| format!("({value} ^ {flip})"))
}

fn masked(table: &[Option<u8>; 256], value: &str) -> Option<String> {
    for selected in [true, false] {
        let matches = |x: u8| table[usize::from(x)].is_some() == selected;
        let mut bytes = (0..=u8::MAX).filter(|&x| matches(x));
        let first = bytes.next()?;
        let mask = bytes.fold(u8::MAX, |m, x| m & !(first ^ x));
        let tag = first & mask;
        if (0..=u8::MAX).all(|x| matches(x) == (x & mask == tag)) {
            let op = if selected { "==" } else { "!=" };
            return Some(format!("({value} & {mask}) {op} {tag}"));
        }
    }
    None
}

pub(super) fn terms(table: &[Option<u8>; 256], old: &str) -> Option<(String, String, String)> {
    let mut members = [0; 4];
    let mut rows = Vec::new();
    for (x, &entry) in table.iter().enumerate() {
        if let Some(y) = entry {
            members[x / 64] |= 1 << (x % 64);
            rows.push((x as u8, y));
        }
    }
    let condition = |value: &str| match rows.len() {
        0 => Some(format!("{value} > 255")),
        256 => Some(format!("{value} <= 255")),
        _ => membership(&members, value).or_else(|| masked(table, value)),
    };
    Some((
        condition("s[n - 1]")?,
        condition(old)?,
        expression(&rows, old)?,
    ))
}
