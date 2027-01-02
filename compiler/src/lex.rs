#[derive(Clone, Copy, Debug)]
pub struct Token<'a> {
    pub line: usize,
    pub text: &'a str,
}

pub(crate) fn keyword(id: &str) -> bool {
    matches!(
        id,
        "_" | "fn"
            | "impl"
            | "extern"
            | "unsafe"
            | "ptr"
            | "let"
            | "const"
            | "struct"
            | "enum"
            | "match"
            | "try"
            | "brand"
            | "using"
            | "finally"
            | "fail"
            | "if"
            | "else"
            | "while"
            | "for"
            | "return"
            | "true"
            | "false"
            | "mut"
            | "break"
            | "continue"
            | "pub"
            | "with"
            | "requires"
            | "ensures"
            | "forall"
            | "in"
    )
}

fn quoted(bytes: &[u8], line: usize, mut push: impl FnMut(u8)) -> Result<usize, String> {
    let incomplete = || format!("line {line}: unterminated byte literal");
    let mut at = 1;
    loop {
        let c = *bytes.get(at).ok_or_else(incomplete)?;
        at += 1;
        match c {
            b'"' => return Ok(at),
            b'\\' => {
                let escape = *bytes.get(at).ok_or_else(incomplete)?;
                at += 1;
                push(match escape {
                    b'"' | b'\\' => escape,
                    b'n' => b'\n',
                    b'r' => b'\r',
                    b't' => b'\t',
                    b'0' => 0,
                    b'x' => {
                        let invalid = || {
                            format!("line {line}: expected two hexadecimal digits in byte escape")
                        };
                        let digit = |i| {
                            bytes
                                .get(i)
                                .and_then(|&x| char::from(x).to_digit(16))
                                .ok_or_else(invalid)
                        };
                        let n = digit(at)? * 16 + digit(at + 1)?;
                        at += 2;
                        n as u8
                    }
                    _ => return Err(format!("line {line}: unknown byte escape")),
                });
            }
            32..=126 => push(c),
            _ => {
                return Err(format!(
                    "line {line}: expected printable ASCII or an escape in byte literal"
                ))
            }
        }
    }
}

pub(crate) fn literal(token: Token<'_>) -> Result<crate::tree::Bytes, String> {
    let mut data = Vec::with_capacity(token.text.len() - 2);
    quoted(token.text.as_bytes(), token.line, |b| data.push(b))?;
    Ok(crate::tree::Bytes::new(data))
}

pub fn tokens(file: &str) -> Result<Vec<Token<'_>>, String> {
    let bytes = file.as_bytes();
    let mut out = Vec::new();
    let (mut line, mut at) = (1, 0);
    while at < bytes.len() {
        let from = at;
        let c = bytes[at];
        at += 1;
        if c.is_ascii_whitespace() {
            line += usize::from(c == b'\n');
            continue;
        }
        if c == b'/' && bytes.get(at) == Some(&b'/') {
            while at < bytes.len() && bytes[at] != b'\n' {
                at += 1;
            }
            continue;
        }
        if c == b'"' {
            at = from + quoted(&bytes[from..], line, |_| {})?;
        } else if c.is_ascii_alphanumeric() || c == b'_' {
            while at < bytes.len() && (bytes[at].is_ascii_alphanumeric() || bytes[at] == b'_') {
                at += 1;
            }
        } else if b"+-*/%<>=!()[]{}.,:;?&|^".contains(&c) {
            if matches!(bytes.get(from..from + 3), Some(b"==>" | b"...")) {
                at += 2;
            } else if matches!(
                bytes.get(from..at + 1),
                Some(
                    b"->"
                        | b"::"
                        | b".."
                        | b"=="
                        | b"!="
                        | b"<="
                        | b">="
                        | b"&&"
                        | b"||"
                        | b"<<"
                        | b">>"
                )
            ) {
                at += 1;
            }
        } else {
            return Err(format!("line {line}: unexpected input at byte {from}"));
        }
        out.push(Token {
            line,
            text: &file[from..at],
        });
    }
    out.push(Token { line, text: "" });
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn tracks_lines_and_token_boundaries() {
        let body = tokens("x<=20 && y[..]\n ->(a,0)").unwrap();
        assert_eq!(body[1].text, "<=");
        assert_eq!(body[6].text, "..");
        assert_eq!(body[8].line, 2);
        assert!(tokens("a + £").is_err());
    }
}
