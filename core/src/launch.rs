use crate::images;
use pel_core::flow::separate::Session;
use pel_core::flow::Prepared;
use pel_core::parse::module::Imports;
use pel_core::parse::place::{placed, Places, MARK};
use pel_core::parse::Launch;
use std::cell::OnceCell;
use std::io::{self, BufRead, Read, Write};

pub fn read<const N: usize>(input: &mut impl Read) -> io::Result<[u8; N]> {
    let mut data = [0; N];
    input.read_exact(&mut data)?;
    Ok(data)
}

pub fn count(input: &mut impl Read) -> io::Result<u32> {
    read(input).map(u32::from_be_bytes)
}

pub fn counted(output: &mut impl Write, text: &str) -> io::Result<()> {
    let n = u32::try_from(text.len()).map_err(io::Error::other)?;
    output.write_all(&n.to_be_bytes())?;
    output.write_all(text.as_bytes())
}

fn diagnostic(source: &str, error: String) -> String {
    let why = if error.starts_with("line ") {
        error
    } else {
        placed(&[source.to_string()], error)
    };
    if source.starts_with(MARK) {
        Places::of(source).told(&why)
    } else {
        why
    }
}

#[derive(PartialEq)]
pub struct Snapshot {
    pub source: String,
    pub files: Vec<String>,
}

impl Snapshot {
    pub fn read(input: &mut impl Read) -> io::Result<Result<Self, String>> {
        let imports = count(input)?;
        let mut text = || -> io::Result<_> {
            let n = u64::from(count(input)?);
            let mut part = Vec::new();
            if input.take(n).read_to_end(&mut part)? as u64 != n {
                return Err(io::ErrorKind::UnexpectedEof.into());
            }
            Ok(String::from_utf8(part))
        };
        let source = text()?;
        let mut parts = Vec::new();
        for _ in 0..imports {
            parts.push(text()?);
        }
        let files = parts.into_iter().collect::<Result<_, _>>();
        Ok(source
            .and_then(|source| files.map(|files| Self { source, files }))
            .map_err(|_| "stream did not contain valid UTF-8".into()))
    }
}

struct Selected {
    inputs: Snapshot,
    program: Prepared,
    sizes: String,
}

impl Selected {
    fn prepare(
        previous: Option<Self>,
        inputs: Snapshot,
        imports: &Imports,
        launch: &mut Launch,
        name: &str,
        offer: impl FnOnce(Option<&str>) -> Result<bool, String>,
    ) -> Result<Self, String> {
        let previous = match previous {
            Some(old) if old.inputs == inputs => {
                offer(Some(old.program.source()))?;
                return Ok(old);
            }
            other => other,
        };
        let used = inputs.files.iter().map(String::as_str).collect::<Vec<_>>();
        let chosen = launch
            .select_with(imports, &inputs.source, name, &used, offer)
            .map_err(|error| {
                let mut files = std::iter::once(&inputs.source).chain(&inputs.files);
                match files.find(|s| s.starts_with(MARK)) {
                    Some(src) => Places::of(src).told(&error),
                    None => error,
                }
            })?;
        let program = match previous {
            Some(old) if old.program.source() == chosen => return Ok(Self { inputs, ..old }),
            old => Prepared::new(&chosen, old.map(|old| old.program), launch)
                .map_err(|error| diagnostic(&chosen, error))?,
        };
        let mut sizes = String::new();
        for n in program.entry().sizes() {
            sizes.push_str(&n.map_or_else(|| "-".into(), |n| n.to_string()));
            sizes.push('\n');
        }
        Ok(Self {
            inputs,
            program,
            sizes,
        })
    }

    fn fits(&self, rooms: &[u64]) -> Result<(), String> {
        self.program
            .entry()
            .fits(rooms)
            .map_err(|e| diagnostic(self.program.source(), e))
    }
}

pub fn refused(output: &mut impl Write, error: &str) -> io::Result<()> {
    output.write_all(&[1])?;
    counted(output, error)
}

fn preview(output: &mut impl Write, parts: &[(&str, &str)]) -> io::Result<bool> {
    let n = u32::try_from(parts.len()).map_err(io::Error::other)?;
    output.write_all(&[2])?;
    output.write_all(&n.to_be_bytes())?;
    for (name, text) in parts {
        counted(output, name)?;
        counted(output, text)?;
    }
    output.flush()?;
    Ok(n != 0)
}

fn serve(
    name: &str,
    mut images: Option<Session>,
    mut input: impl BufRead,
    mut output: impl Write,
) -> io::Result<()> {
    let files = OnceCell::new();
    let mut imports = None;
    let mut launch = Launch::default();
    let mut active = None;
    while !input.fill_buf()?.is_empty() {
        let result = match read(&mut input)? {
            [action @ (b'?' | b'+')] => {
                let previous = active.take();
                Snapshot::read(&mut input)?.and_then(|inputs| {
                    let index = imports.get_or_insert_with(|| {
                        let base = files.get_or_init(|| inputs.files.clone());
                        Imports::new(&base.iter().map(String::as_str).collect::<Vec<_>>())
                    });
                    active = Some(Selected::prepare(
                        previous,
                        inputs,
                        index,
                        &mut launch,
                        name,
                        |text| {
                            if action == b'?' {
                                return Ok(false);
                            }
                            let bodies = text
                                .and_then(|src| images.as_mut()?.preview(src))
                                .unwrap_or_default();
                            preview(&mut output, &bodies).map_err(|e| e.to_string())
                        },
                    )?);
                    Ok(active.as_ref())
                })
            }
            [b'!'] => {
                let mut rooms = Vec::new();
                for _ in 0..count(&mut input)? {
                    rooms.push(u64::from_be_bytes(read(&mut input)?));
                }
                active
                    .as_ref()
                    .ok_or_else(|| "select a function before checking rooms".to_string())
                    .and_then(|selected| selected.fits(&rooms))
                    .map(|()| None)
            }
            [b'='] if images.is_some() => {
                let made = match (&mut active, &mut images) {
                    (Some(selection), Some(session)) => selection
                        .program
                        .compile(session)
                        .map_err(|e| images::error(selection.program.source(), e)),
                    _ => Err("select a function before compilation".into()),
                };
                images::answer(&mut output, made)?;
                continue;
            }
            _ => Err("unknown launch request".into()),
        };
        match result {
            Ok(reply) => {
                output.write_all(&[0])?;
                if let Some(chosen) = reply {
                    counted(&mut output, chosen.program.source())?;
                    counted(&mut output, &chosen.sizes)?;
                }
            }
            Err(error) => refused(&mut output, &error)?,
        }
        output.flush()?;
    }
    Ok(())
}

pub fn run(name: &str, images: Option<Session>) -> io::Result<()> {
    let mut output = io::stdout().lock();
    match serve(name, images, io::stdin().lock(), &mut output) {
        Err(error) if error.kind() == io::ErrorKind::UnexpectedEof => {
            refused(&mut output, "incomplete launch request")?;
            output.flush()
        }
        other => other,
    }
}
