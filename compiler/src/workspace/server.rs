use super::{Analyzer, Change, Snapshot, Workspace};
use std::io::{self, BufRead, Write};

fn protocol(msg: &str) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidInput, msg)
}

fn number<T: std::str::FromStr>(v: &str) -> io::Result<T> {
    v.parse().map_err(|_| protocol("invalid number"))
}

fn text(input: &mut impl BufRead, size: &str) -> io::Result<String> {
    let len = number(size)?;
    let mut data = Vec::new();
    data.try_reserve_exact(len)
        .map_err(|_| protocol("request too large"))?;
    data.resize(len, 0);
    input.read_exact(&mut data)?;
    String::from_utf8(data).map_err(|_| protocol("invalid source encoding"))
}

fn changed(
    out: &mut impl Write,
    space: &Workspace,
    result: Result<Change, String>,
) -> io::Result<()> {
    let version = space.revision();
    match result {
        Ok(delta) => writeln!(
            out,
            "updated {version} {} {} {}",
            u8::from(delta.changed),
            delta.reindexed,
            delta.bytes
        ),
        Err(reason) => error(out, version, "edit", &reason),
    }
}

fn error(out: &mut impl Write, version: u64, stage: &str, why: &str) -> io::Result<()> {
    writeln!(out, "error {version} {stage} {}", why.len())?;
    out.write_all(why.as_bytes())
}

fn describe(out: &mut impl Write, request: &Snapshot) -> io::Result<()> {
    writeln!(
        out,
        "origins {} {}",
        request.revision(),
        request.declarations().len()
    )?;
    for def in request.declarations() {
        let kind = if def.record {
            "record"
        } else if def.signature {
            "signature"
        } else if def.constant {
            "constant"
        } else {
            "function"
        };
        writeln!(
            out,
            "{kind} {} {} {} {} {} {} {}",
            def.module,
            def.name,
            def.offset,
            def.source.start,
            def.interface_end,
            def.source.end,
            def.requirements.join(",")
        )?;
    }
    Ok(())
}

fn bindings(out: &mut impl Write, request: &Snapshot) -> io::Result<()> {
    write!(
        out,
        "bindings {} {} {}",
        request.revision(),
        request.declarations().len(),
        request.policies().len()
    )?;
    if !request.contracts().is_empty() {
        write!(out, " {}", request.contracts().len())?;
    }
    writeln!(out)?;
    for d in request.declarations() {
        writeln!(
            out,
            "binding {} {} {} {} {}",
            d.module,
            d.name,
            d.resolved,
            u8::from(d.sealed),
            u8::from(d.private)
        )?;
    }
    for (kind, declarations) in [
        ("policy", request.policies()),
        ("contract", request.contracts()),
    ] {
        for p in declarations {
            writeln!(out, "{kind} {} {} {}", p.module, p.name, p.text.len())?;
            out.write_all(p.text.as_bytes())?;
        }
    }
    Ok(())
}

struct Pending {
    version: u64,
    request: Option<Snapshot>,
}

#[derive(Default)]
struct Host {
    units: super::Session,
    generator: super::Generator,
    state: Workspace,
    ticket: u64,
    pending: Option<Pending>,
}

impl Host {
    fn issue(&mut self, request: Option<Snapshot>) -> io::Result<()> {
        self.ticket = self
            .ticket
            .checked_add(1)
            .ok_or_else(|| protocol("request overflow"))?;
        self.pending = Some(Pending {
            version: self.state.revision(),
            request,
        });
        Ok(())
    }
    fn generate(&mut self, words: &[&str], out: &mut impl Write) -> io::Result<()> {
        self.pending = None;
        let [base, module, symbol, previous, width, abi, platform, mode, boundary, ranges, hooks, sharing @ ..] =
            words
        else {
            return Err(protocol("invalid generation request"));
        };
        let version = self.state.revision();
        if number::<u64>(base)? != version {
            return error(out, version, "select", "stale revision");
        }
        let setting = |value: &str, on: &str, off: &str| match value {
            x if x == on => Ok(true),
            x if x == off => Ok(false),
            _ => Err(protocol("invalid generation option")),
        };
        let settings = super::Settings {
            width: number(width)?,
            share_brands: match sharing {
                [] | ["distinct"] => false,
                ["shared"] => true,
                _ => return Err(protocol("invalid identity sharing option")),
            },
            abi: match *abi {
                "fields" => crate::arm64::Abi::Fields,
                "mixed" => crate::arm64::Abi::Mixed,
                "indirect" => crate::arm64::Abi::Indirect,
                _ => return Err(protocol("invalid calling convention")),
            },
            linux: setting(platform, "linux", "macos")?,
            executable: setting(mode, "exe", "object")?,
            assume_inputs: setting(boundary, "assume", "check")?,
            ranges: setting(ranges, "ranges", "all")?,
            hooks: setting(hooks, "hooks", "libc")?,
        };
        let emission = match self.generator.generate(
            &mut self.state,
            module,
            symbol,
            settings,
            number(previous)?,
        ) {
            Ok(value) => value,
            Err(reason) => return error(out, version, "generate", &reason),
        };
        self.issue(None)?;
        writeln!(
            out,
            "generated {version} {} {} {} {} {} {} {} {}",
            self.ticket,
            emission.generation,
            u8::from(emission.reset),
            emission.total,
            emission.chunks.len(),
            emission.update.changed.len(),
            emission.update.declarations,
            emission.update.selected_bytes
        )?;
        for (id, bytes) in emission.chunks {
            writeln!(out, "unit {id} {}", bytes.len())?;
            out.write_all(&bytes)?;
        }
        Ok(())
    }
    fn analyze(
        &mut self,
        base: u64,
        module: &str,
        symbol: &str,
        out: &mut impl Write,
    ) -> io::Result<()> {
        self.pending = None;
        let version = self.state.revision();
        if base != version {
            return error(out, version, "select", "stale revision");
        }
        match self.units.analyze(&mut self.state, module, symbol) {
            Ok(row) => {
                self.issue(None)?;
                let kind = if row.reused { "reused" } else { "checked" };
                writeln!(
                    out,
                    "analyzed {version} {} {kind} {} {} {} {}",
                    self.ticket,
                    row.declarations,
                    row.changed.len(),
                    u8::from(row.rebuilt),
                    row.selected_bytes
                )
            }
            Err(reason) => error(out, version, "type", &reason),
        }
    }

    fn request(
        &mut self,
        base: u64,
        module: &str,
        name: &str,
        cache: Option<&mut Analyzer>,
        out: &mut impl Write,
    ) -> io::Result<()> {
        self.pending = None;
        let version = self.state.revision();
        if base != version {
            return error(out, version, "select", "stale revision");
        }
        let request = match self.state.snapshot(module, name) {
            Err(why) => return error(out, version, "select", &why),
            Ok(r) => r,
        };
        let kind = if let Some(analyzer) = cache {
            let checked = analyzer.check(request.clone());
            if let Err(why) = checked.result.as_ref() {
                return error(out, version, "type", why);
            }
            if checked.reused {
                "reused"
            } else {
                "checked"
            }
        } else {
            "selected"
        };
        self.issue(Some(request.clone()))?;
        writeln!(
            out,
            "ready {version} {} {kind} {} {}",
            self.ticket,
            request.declarations().len(),
            request.source().len()
        )?;
        out.write_all(request.source().as_bytes())?;
        Ok(())
    }
    fn outstanding(&self, target: u64) -> Option<&Pending> {
        self.pending
            .as_ref()
            .filter(|r| self.ticket == target && self.state.revision() == r.version)
    }
}

pub fn serve(mut input: impl BufRead, mut out: impl Write) -> io::Result<()> {
    let mut host = Host::default();
    let mut cache = Analyzer::new(16);
    let mut command = String::new();
    while input.read_line(&mut command)? > 0 {
        let words: Vec<_> = command.split_ascii_whitespace().collect();
        let version = host.state.revision();
        match words.as_slice() {
            [kind @ ("set" | "policy"), base, name, n] => {
                let body = text(&mut input, n)?;
                let result = if *kind == "policy" {
                    host.state.policy(number(base)?, name, &body)
                } else {
                    host.state.set(number(base)?, name, &body)
                };
                changed(&mut out, &host.state, result)?;
            }
            ["bind", base, module, function, n] => {
                let body = text(&mut input, n)?;
                let result = host.state.bind(number(base)?, module, function, &body);
                changed(&mut out, &host.state, result)?;
            }
            ["unbind", base, module, function] => {
                let result = host.state.unbind(number(base)?, module, function);
                changed(&mut out, &host.state, result)?;
            }
            ["edit", base, name, a, b, n] => {
                let body = text(&mut input, n)?;
                let result = host
                    .state
                    .edit(number(base)?, name, number(a)?..number(b)?, &body);
                changed(&mut out, &host.state, result)?;
            }
            ["delete", base, name] => {
                let result = host.state.remove(number(base)?, name);
                changed(&mut out, &host.state, result)?;
            }
            [action @ ("check" | "select"), base, name, symbol] => {
                host.request(
                    number(base)?,
                    name,
                    symbol,
                    (*action == "check").then_some(&mut cache),
                    &mut out,
                )?;
            }
            ["generate", inputs @ ..] => host.generate(inputs, &mut out)?,
            ["analyze", base, module, symbol] => {
                host.analyze(number(base)?, module, symbol, &mut out)?
            }
            [action @ ("origins" | "bindings"), value] => match host
                .outstanding(number(value)?)
                .and_then(|p| p.request.as_ref())
            {
                Some(request) if *action == "bindings" => bindings(&mut out, request)?,
                Some(request) => describe(&mut out, request)?,
                _ => writeln!(out, "stale {version}")?,
            },
            ["confirm", value] => {
                let target = number::<u64>(value)?;
                if host.outstanding(target).is_some() {
                    host.pending = None;
                    writeln!(out, "current {version} {target}")?;
                } else {
                    if target == host.ticket {
                        host.pending = None;
                    }
                    writeln!(out, "stale {version}")?;
                }
            }
            ["quit"] => break,
            _ => return Err(protocol("invalid workspace command")),
        }
        command.clear();
        out.flush()?;
    }
    Ok(())
}
