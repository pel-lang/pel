use std::cell::RefCell;

thread_local! {
    static STOP: RefCell<Option<String>> = const { RefCell::new(None) };
    static FAST: bool = std::env::var("PEL_FAST").is_ok_and(|v| v == "1");
    static FOCUS: Option<String> = crate::request::var("PEL_FOCUS").ok().filter(|v| !v.is_empty());
}

pub fn fast() -> bool {
    FAST.with(|f| *f) || focus().is_some()
}

pub fn focus() -> Option<String> {
    FOCUS.with(|f| f.clone())
}

pub fn stopped() -> Option<String> {
    STOP.with(|s| s.borrow().clone())
}

pub fn stop(e: &str) {
    STOP.with(|s| {
        let mut s = s.borrow_mut();
        if s.is_none() {
            *s = Some(e.to_string());
        }
    });
}

pub fn fatal(e: &str) -> bool {
    e.starts_with("sep: ") && e.contains("\n  condition: ")
}

pub fn admit(concl: &pel_hol::term::Term) -> crate::Res<pel_hol::thm::Thm> {
    crate::derive::spec(concl, &pel_hol::thm::Thm::assume(&crate::syntax::term("!focus:bool. focus")?)?)
}
