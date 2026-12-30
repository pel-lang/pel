use crate::launch::{count, counted, read, refused, Snapshot};
use crate::{images, obligations};
use pel_core::parse::module::{Imports, Retained};
use std::cell::OnceCell;
use std::io::{self, BufRead, Write};

pub fn serve(name: &str) -> io::Result<()> {
    let mut input = io::stdin().lock();
    let mut output = io::BufWriter::new(io::stdout().lock());
    let files = OnceCell::new();
    let mut imports = None;
    let mut retained = Retained::default();
    let mut ready = false;
    let mut previous = Vec::new();
    while !input.fill_buf()?.is_empty() {
        match read(&mut input)? {
            [b'M'] => {
                ready = false;
                let result = Snapshot::read(&mut input)?.and_then(|inputs| {
                    let index = imports.get_or_insert_with(|| {
                        let base = files.get_or_init(|| inputs.files.clone());
                        Imports::new(&base.iter().map(String::as_str).collect::<Vec<_>>())
                    });
                    let used = inputs.files.iter().map(String::as_str).collect::<Vec<_>>();
                    let (src, program) = retained.inventory(index, &inputs.source, name, &used)?;
                    Ok(obligations::inventory(src, &program))
                });
                match result {
                    Ok(members) => {
                        output.write_all(&[0])?;
                        counted(&mut output, &members)?;
                        ready = true;
                    }
                    Err(error) => refused(&mut output, &error)?,
                }
            }
            [b'B'] => {
                let count = count(&mut input)?;
                let names = (0..count)
                    .map(|_| images::source(&mut input))
                    .collect::<io::Result<Vec<_>>>()?;
                let names = names.into_iter().collect::<Result<Vec<_>, _>>();
                let result = names.and_then(|names| {
                    if !ready {
                        return Err("select a program before asking for bodies".into());
                    }
                    let bodies = retained.entries(&names)?;
                    Ok(names.into_iter().zip(bodies).collect::<Vec<_>>())
                });
                match result {
                    Err(error) => refused(&mut output, &error)?,
                    Ok(entries) => {
                        output.write_all(&[0])?;
                        output.write_all(&count.to_be_bytes())?;
                        for (k, entry) in entries.iter().enumerate() {
                            if previous.get(k) == Some(entry) {
                                output.write_all(&[2])?;
                            } else {
                                match &entry.1 {
                                    Ok(body) => {
                                        output.write_all(&[0])?;
                                        counted(&mut output, body)?;
                                    }
                                    Err(e) => refused(&mut output, e)?,
                                }
                            }
                        }
                        previous = entries;
                    }
                }
            }
            _ => return Err(io::ErrorKind::InvalidData.into()),
        }
        output.flush()?;
    }
    Ok(())
}
