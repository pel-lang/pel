use crate::model::Size;

pub(super) fn length(s: &str) -> Result<usize, &'static str> {
    let delimiter = s.as_bytes()[1];
    let mut escaped = false;
    for (i, c) in s.bytes().enumerate().skip(2) {
        if escaped {
            escaped = false;
        } else if c == b'\\' {
            escaped = true;
        } else if c == delimiter {
            return Ok(i + 1);
        }
    }
    Err("unterminated byte literal")
}

pub(super) fn decode(token: &str) -> Result<Vec<u8>, String> {
    let mut bytes = token[2..token.len() - 1].bytes();
    let mut result = Vec::new();
    while let Some(b) = bytes.next() {
        result.push(match b {
            b'\\' => match bytes.next() {
                Some(b'0') => 0,
                Some(b'n') => b'\n',
                Some(b'r') => b'\r',
                Some(b't') => b'\t',
                Some(c @ (b'\\' | b'\'' | b'"')) => c,
                Some(b'x') => {
                    let mut digit = || {
                        bytes
                            .next()
                            .and_then(|b| char::from(b).to_digit(16))
                            .ok_or("expected two hex digits after \\x")
                    };
                    (digit()? * 16 + digit()?) as u8
                }
                _ => return Err("invalid escape in a byte literal".into()),
            },
            b' '..=b'~' => b,
            _ => return Err("use ASCII or a \\xNN escape in a byte literal".into()),
        });
    }
    Ok(result)
}

pub(super) fn number(token: &str) -> Option<u64> {
    let (digits, base) = match token.strip_prefix("0x") {
        Some(rest) => (rest, 16),
        None => (token, 10),
    };
    let whole = |part: &str| !part.is_empty() && part.chars().all(|c| c.is_digit(base));
    digits.split('_').all(whole).then_some(())?;
    u64::from_str_radix(&digits.replace('_', ""), base).ok()
}

pub(super) fn word(bytes: &[u8]) -> u64 {
    let digits = bytes.iter().rev();
    digits.fold(0, |n, b| n << 8 | u64::from(*b))
}

pub(crate) fn words(bytes: &[u8]) -> Vec<(u64, u64, Size)> {
    let mut found = Vec::new();
    let mut from = 0;
    for (n, size) in [
        (8, Size::Double),
        (4, Size::Word),
        (2, Size::Half),
        (1, Size::Byte),
    ] {
        while bytes.len() - from >= n {
            found.push((from as u64, word(&bytes[from..from + n]), size));
            from += n;
        }
    }
    found
}
