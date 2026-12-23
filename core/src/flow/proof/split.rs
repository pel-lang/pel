use std::fmt::Write;

const WHOLE: usize = 16 << 20;
const LEAST: usize = 5 << 20;
const FILES: usize = 48;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Place {
    Common,
    Own(usize),
    Join,
    Back,
}

pub struct File {
    pub name: String,
    pub text: String,
    pub proves: Vec<String>,
    pub uses: Vec<String>,
}

pub(super) fn mark(out: &mut String, place: Place) {
    let name = match place {
        Place::Common => "c".into(),
        Place::Own(tag) => tag.to_string(),
        Place::Join => "j".into(),
        Place::Back => "b".into(),
    };
    write!(out, "\u{6}{name}\u{7}").unwrap();
}

fn name(at: usize) -> String {
    format!("piece{at:02}")
}

fn pieces(text: &str) -> Vec<(Place, &str)> {
    let mut out = Vec::new();
    let mut parts = text.split('\u{6}');
    let mut now = (Place::Common, Place::Common);
    out.push((now.0, parts.next().unwrap_or_default()));
    for part in parts {
        let (name, rest) = part.split_once('\u{7}').expect("a marked piece");
        now = match name {
            "c" => (Place::Common, now.0),
            "j" => (Place::Join, now.0),
            "b" => (now.1, now.1),
            tag => (Place::Own(tag.parse().expect("a function")), now.0),
        };
        out.push((now.0, rest));
    }
    out
}

fn grouped(own: &[(usize, String)], limit: usize) -> Vec<usize> {
    let mut sizes = Vec::<usize>::new();
    let mut room = 0;
    for (_, text) in own {
        match sizes.last_mut() {
            Some(n) if text.len() <= room => {
                *n += 1;
                room -= text.len();
            }
            _ => {
                sizes.push(1);
                room = limit.saturating_sub(text.len());
            }
        }
    }
    sizes
}

pub(super) fn split(text: String, count: usize, apart: bool) -> (Vec<File>, String) {
    let pieces = pieces(&text);
    if !apart && text.len() < WHOLE {
        return (Vec::new(), pieces.iter().map(|p| p.1).collect());
    }
    let gather = |place: Place| {
        let own = pieces.iter().filter(|p| p.0 == place);
        own.map(|p| p.1).collect::<String>()
    };
    let own = (0..=count).map(|tag| (tag, gather(Place::Own(tag))));
    let own = own.filter(|(_, text)| !text.is_empty()).collect::<Vec<_>>();
    let mut limit = if apart { 1 } else { LEAST };
    let mut sizes = grouped(&own, limit);
    while sizes.len() >= FILES {
        limit += limit.div_ceil(4);
        sizes = grouped(&own, limit);
    }
    let mut own = own.into_iter();
    let groups = sizes.into_iter().map(|n| {
        let (tags, texts) = own.by_ref().take(n).unzip::<_, _, Vec<_>, Vec<_>>();
        (tags, texts.concat())
    });
    let groups = groups.collect::<Vec<_>>();
    let (common, join) = (gather(Place::Common), gather(Place::Join));
    drop(pieces);
    drop(text);
    let mut files = vec![File {
        name: name(0),
        text: common,
        proves: Vec::new(),
        uses: Vec::new(),
    }];
    for (tags, text) in groups {
        let proves = |t: &usize| ["unit", "cut"].map(|kind| format!("{kind}{t}"));
        let lists = tags.iter().map(|t| format!("list{t}_def"));
        files.push(File {
            name: name(files.len()),
            text,
            proves: tags.iter().flat_map(proves).chain(lists).collect(),
            uses: vec![name(0)],
        });
    }
    (files, join)
}
