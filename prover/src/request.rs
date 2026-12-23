use std::cell::RefCell;
use std::collections::HashMap;
use std::fmt::Write;

#[derive(Default)]
struct Request {
    options: HashMap<String, Option<String>>,
    output: String,
    errors: String,
}

#[path = "search.rs"]
mod options;

pub use options::Search;

fn read_search() -> Search {
    Search::read(|key| var(key).as_deref() == Ok("1"))
}

pub(crate) fn search() -> Search {
    SEARCH.with(std::cell::Cell::get)
}

thread_local! {
    static SEARCH: std::cell::Cell<Search> = std::cell::Cell::new(read_search());
    static CURRENT: RefCell<Option<Request>> = const { RefCell::new(None) };
}

pub fn open() {
    SEARCH.with(|s| s.set(Search { open: true, ..s.get() }));
}

static SERIAL: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

pub(crate) fn serial() -> u64 {
    SERIAL.load(std::sync::atomic::Ordering::Relaxed)
}

pub fn begin(options: HashMap<String, Option<String>>) {
    SERIAL.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    CURRENT.with(|cell| {
        let mut current = cell.borrow_mut();
        assert!(current.is_none());
        *current = Some(Request {
            options,
            ..Default::default()
        });
    });
    SEARCH.set(read_search());
}

pub fn finish() -> (String, String) {
    let request = CURRENT.with(|cell| cell.take()).expect("no active request");
    SEARCH.set(read_search());
    (request.output, request.errors)
}

pub(crate) fn compact_labels() -> bool {
    CURRENT.with(|cell| {
        let current = cell.borrow();
        current.as_ref().and_then(|r| r.options.get("PEL_LABEL_COMPACT")).and_then(Option::as_deref) == Some("1")
    })
}

pub fn var(key: &str) -> Result<String, std::env::VarError> {
    CURRENT.with(|cell| {
        let current = cell.borrow();
        match current.as_ref().and_then(|r| r.options.get(key)) {
            Some(value) => value.clone().ok_or(std::env::VarError::NotPresent),
            None => std::env::var(key),
        }
    })
}

pub fn line(args: std::fmt::Arguments<'_>, error: bool) {
    CURRENT.with(|cell| {
        if let Some(r) = cell.borrow_mut().as_mut() {
            let out = if error { &mut r.errors } else { &mut r.output };
            let _ = writeln!(out, "{args}");
        } else if error {
            std::eprintln!("{args}");
        } else {
            std::println!("{args}");
        }
    })
}

#[macro_export]
macro_rules! println {
    () => { $crate::request::line(format_args!(""), false) };
    ($($args:tt)*) => { $crate::request::line(format_args!($($args)*), false) };
}

#[macro_export]
macro_rules! eprintln {
    () => { $crate::request::line(format_args!(""), true) };
    ($($args:tt)*) => { $crate::request::line(format_args!($($args)*), true) };
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn search_options_are_scoped_to_one_worker_request() {
        let initial = search();
        for bits in [63u8, 0, 1, 2, 4, 8, 16, 32, 0] {
            let keys = Search::OPTIONS;
            let values = keys.into_iter().enumerate().map(|(i, key)| {
                (key.to_owned(), (bits & (1 << i) != 0).then(|| "1".to_owned()))
            });
            begin(values.collect());
            assert_eq!(search().key(), std::array::from_fn(|i| (bits >> i) & 1));
            finish();
            assert_eq!(search(), initial);
        }
    }
}
