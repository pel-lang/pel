from specs import SUPPORT, Specs

WRAPPED = b"""
pub fn parsed(s: &[u8], out: &mut [u64]) -> usize
    requires s.len() > 0, s.len() <= FAR, out.len() >= 2
{
    let (state, end, n, a, b, c, e, p) = parse(s);
    out[0] = state;
    out[1] = end;
    return n;
}

pub fn written(d: &mut [u8], v: &[u8], n: usize) -> usize
    requires d.len() >= 32, v.len() <= FAR
{
    if v.len() > 0 { return bulk(d, 0, v); }
    return number(d, n);
}
"""


def header(source):
    return SUPPORT + "".join(
        Specs(source(name), name).emit(*wanted)
        for name, wanted in {
            "json": ("state", "finished", "deep"),
            "redis": ("well", "place", "number"),
            "server": ("whole", "begin", "numeral", "reply"),
        }.items()
    )


def sources(source, choose):
    server = source("server").replace(b"\npub fn ", b"\nfn ") + WRAPPED
    used = (source("log"), source("cache"))
    names = ("double", "halfway", "powers", "nearest", "limbs", "scan", "exact")
    names += ("value", "nesting", "integer", "spelling", "events", "refusals")
    names += ("reader", "dotted", "rounds", "reading")
    reader = tuple(map(source, names))
    return {
        "validate": source("json"),
        "json_read": choose(source("document"), "json_read", reader),
        "redis_serve": choose(source("redis"), "redis_serve", (source("store"),)),
        "parsed": choose(server, "parsed", used),
        "written": choose(server, "written", used),
    }
