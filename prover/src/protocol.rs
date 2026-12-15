use std::io::{self, Read, Write};

const MAX_BYTES: usize = 32 << 20;
const MAX_FIELDS: usize = 65536;

fn invalid() -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, "invalid prover request frame")
}

pub fn send(mut output: impl Write, fields: &[String]) -> io::Result<()> {
    let bytes = fields
        .iter()
        .try_fold(0usize, |n, s| n.checked_add(s.len()))
        .ok_or_else(invalid)?;
    if fields.is_empty() || fields.len() > MAX_FIELDS || bytes > MAX_BYTES {
        return Err(invalid());
    }
    output.write_all(&(fields.len() as u32).to_be_bytes())?;
    for field in fields {
        output.write_all(&(field.len() as u32).to_be_bytes())?;
        output.write_all(field.as_bytes())?;
    }
    output.flush()
}

pub fn receive(mut input: impl Read) -> io::Result<Option<Vec<String>>> {
    let mut len = [0; 4];
    if input.read(&mut len[..1])? == 0 {
        return Ok(None);
    }
    input.read_exact(&mut len[1..])?;
    let count = u32::from_be_bytes(len) as usize;
    if count == 0 || count > MAX_FIELDS {
        return Err(invalid());
    }
    let mut remaining = MAX_BYTES;
    let mut values = Vec::with_capacity(count);
    for _ in 0..count {
        input.read_exact(&mut len)?;
        let n = u32::from_be_bytes(len) as usize;
        remaining = remaining.checked_sub(n).ok_or_else(invalid)?;
        let mut value = vec![0; n];
        input.read_exact(&mut value)?;
        values.push(String::from_utf8(value).map_err(|_| invalid())?);
    }
    Ok(Some(values))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn frames_are_unambiguous_and_reject_partial_input() {
        let fields = vec!["a\nb".to_string(), "가\0나".to_string(), "".to_string()];
        let mut data = Vec::new();
        send(&mut data, &fields).unwrap();
        for len in 1..data.len() {
            assert!(receive(&data[..len]).is_err());
        }
        assert!(receive(&[][..]).unwrap().is_none());
        assert_eq!(receive(data.as_slice()).unwrap().unwrap(), fields);
        assert!(receive(&[0xff; 4][..]).is_err());
        assert!(receive(&[0, 0, 0, 1, 0xff, 0xff, 0xff, 0xff][..]).is_err());
        assert!(receive(&[0, 0, 0, 1, 0, 0, 0, 1, 0xff][..]).is_err());
        assert!(send(&mut data, &[]).is_err());
    }
}
