use pel_core::flow::separate::{Image, Region, Session};
use pel_core::parse::place::{placed, Places, MARK};
use std::io::{self, BufRead, Read, Write};

pub fn symbols(regions: &[Region]) -> String {
    regions
        .iter()
        .map(|r| format!("{}\t{}\t{}\n", r.name, r.offset, r.size))
        .collect()
}

fn number(out: &mut impl Write, n: usize) -> io::Result<()> {
    let n = u32::try_from(n).map_err(io::Error::other)?;
    out.write_all(&n.to_be_bytes())
}

fn send(out: &mut impl Write, data: &[u8]) -> io::Result<()> {
    number(out, data.len())?;
    out.write_all(data)
}

pub fn error(src: &str, error: String) -> String {
    let places = Places::of(if src.starts_with(MARK) { src } else { "" });
    let told = places.told(&placed(&[src.to_owned()], error));
    if pel_core::heap::gave() {
        pel_core::heap::cause(&told)
    } else {
        told
    }
}

pub fn answer(output: &mut impl Write, made: Result<Image, String>) -> io::Result<()> {
    match made {
        Ok(image) => {
            output.write_all(&[0])?;
            number(output, image.rebuilt)?;
            number(output, image.total)?;
            send(output, &image.body)?;
            send(output, image.facts.as_bytes())?;
            send(output, symbols(&image.regions).as_bytes())?;
        }
        Err(message) => {
            output.write_all(&[1])?;
            send(output, message.as_bytes())?;
        }
    }
    output.flush()
}

fn run(session: &mut Session) -> io::Result<()> {
    let mut input = io::stdin().lock();
    let mut output = io::stdout().lock();
    while !input.fill_buf()?.is_empty() {
        let made =
            source(&mut input)?.and_then(|src| session.compile(&src).map_err(|e| error(&src, e)));
        answer(&mut output, made)?;
    }
    Ok(())
}

pub fn source(input: &mut impl Read) -> io::Result<Result<String, String>> {
    let mut size = [0; 4];
    input.read_exact(&mut size)?;
    let n = u32::from_be_bytes(size);
    let mut data = Vec::new();
    if input.take(u64::from(n)).read_to_end(&mut data)? != n as usize {
        return Err(io::ErrorKind::UnexpectedEof.into());
    }
    Ok(String::from_utf8(data).map_err(|e| e.to_string()))
}

pub fn definitions() -> io::Result<()> {
    use pel_core::parse::module;

    let mut input = io::stdin().lock();
    let mut output = io::stdout().lock();
    while !input.fill_buf()?.is_empty() {
        let mut action = [0];
        input.read_exact(&mut action)?;
        let [action] = action;
        let text = source(&mut input)?;
        let name = (action == b'T').then(|| source(&mut input)).transpose()?;
        let made = text.and_then(|src| {
            if let Some(name) = name {
                return Ok(vec![module::told(&src, &name?, &[])?.into_bytes()]);
            }
            if action == b'N' {
                return Ok(vec![module::names(&src)?.into_bytes()]);
            }
            if action != b'D' {
                return Err("unknown definition request".into());
            }
            let definition = pel_core::parse::define(&src)?;
            let image = match pel_core::route(&src, pel_core::Goal::Image)? {
                pel_core::Route::Graph(unit) => unit.image,
                pel_core::Route::Tree(_) => {
                    let code = pel_core::module::Program::parse(&src, &[])?.compile()?;
                    pel_core::arm::bytes(&code)
                }
            };
            Ok(vec![
                definition.source.into_bytes(),
                definition.interface.into_bytes(),
                image,
            ])
        });
        match made {
            Ok(parts) => {
                output.write_all(&[0])?;
                for bytes in parts {
                    send(&mut output, &bytes)?;
                }
            }
            Err(message) => {
                output.write_all(&[1])?;
                send(&mut output, message.as_bytes())?;
            }
        }
        output.flush()?;
    }
    Ok(())
}

pub fn serve(system: &str, names: &[String]) -> Result<(), String> {
    let mut session = Session::new(system, names)?;
    run(&mut session).map_err(|e| e.to_string())
}
