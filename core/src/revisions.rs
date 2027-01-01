use crate::{execute, launch};
use std::io::{self, BufRead, Read, Write};

fn respond(output: &mut impl Write, done: bool, status: u8, message: &str) -> io::Result<()> {
    output.write_all(&[u8::from(done), status])?;
    launch::counted(output, message)?;
    output.flush()
}

pub fn serve() -> io::Result<()> {
    let mut input = io::stdin().lock();
    let mut output = io::stdout().lock();
    while !input.fill_buf()?.is_empty() {
        let size = launch::count(&mut input)?;
        if size > 128 * 1024 {
            return Err(io::ErrorKind::InvalidData.into());
        }
        let mut frame = vec![0; size as usize];
        input.read_exact(&mut frame)?;
        let args = String::from_utf8(frame).map_err(io::Error::other)?;
        let argv = args.split('\0').map(String::from).collect::<Vec<_>>();
        let last = match argv.get(1).map(String::as_str) {
            Some(
                "select" | "project" | "lemmas" | "page" | "window-page" | "interface"
                | "implement" | "names" | "told",
            ) => false,
            Some("prove" | "split" | "traversal" | "whole" | "whole-split" | "whole-traversal") => {
                true
            }
            _ => {
                respond(&mut output, false, 2, "")?;
                continue;
            }
        };
        let (status, message) = execute(&argv).map_or_else(|e| e, |reply| (0, reply));
        let done = last || pel_core::heap::gave();
        respond(&mut output, done, status, &message)?;
        if done {
            break;
        }
    }
    Ok(())
}
