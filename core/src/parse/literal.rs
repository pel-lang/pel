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
