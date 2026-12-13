use crate::syntax::{Expr, ExprKind, FnDef};

pub(crate) const COUNT: &str = "read.count()";

pub(crate) fn mentions(e: &Expr) -> bool {
    !crate::value::walk(e, &mut |x| !matches!(&x.kind, ExprKind::Var(v) if v == "read" || v == COUNT))
}

#[derive(Clone, Copy)]
pub(crate) enum Observation {
    Bytes,
    Counted,
}

impl Observation {
    pub(crate) fn of(f: &FnDef) -> Self {
        if f.reads.is_some() && f.ensures.iter().any(|e| {
            !crate::value::walk(e, &mut |x| !matches!(&x.kind, ExprKind::Var(v) if v == COUNT))
        }) {
            Self::Counted
        } else {
            Self::Bytes
        }
    }

    pub(crate) fn from_header(header: &str) -> Self {
        if header.ends_with(" (s_read:seq) (n_read:num)") {
            Self::Counted
        } else {
            Self::Bytes
        }
    }

    pub(crate) fn counted(self) -> bool {
        matches!(self, Self::Counted)
    }

    pub(crate) fn binders(self) -> &'static str {
        match self {
            Self::Bytes => " (s_read:seq)",
            Self::Counted => " (s_read:seq) (n_read:num)",
        }
    }

    pub(crate) fn args(self, log: &str) -> String {
        match self {
            Self::Bytes => format!(" (gread {log})"),
            Self::Counted => format!(" (gread {log}) (ecount {log})"),
        }
    }

    pub(crate) fn contract(self, many: bool) -> &'static str {
        match self {
            Self::Counted => "contract_observed",
            Self::Bytes if many => "contract_evn",
            Self::Bytes => "contract_ev",
        }
    }

    pub(crate) fn definitions(self) -> &'static str {
        match self {
            Self::Bytes => "contract_ev_def, contract_evn_def",
            Self::Counted => "contract_observed_def",
        }
    }
}

pub(crate) fn bounds<'a>(
    mut times: String,
    mut bytes: String,
    arguments: impl Iterator<Item = (&'a String, &'a String)>,
) -> (String, String) {
    for (name, actual) in arguments {
        if name != actual {
            times = crate::direct::ident_replace(&times, name, actual);
            bytes = crate::direct::ident_replace(&bytes, name, actual);
        }
    }
    (times, bytes)
}

pub(crate) fn instantiate(text: &str, size: &str, log: &str) -> String {
    use crate::direct::ident_replace;
    let text = text.replace("(sq_len s_read)", size);
    let text = ident_replace(&text, "s_read", &format!("(gread {log})"));
    ident_replace(&text, "n_read", &format!("(ecount {log})"))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn scalar_limits_use_the_entry_registers() {
        let params = ["v_n", "s_buf", "v_n1"].map(String::from);
        let args = ["(r 0)", "s_buf", "(r 3)"].map(String::from);
        let (k, n) = bounds("v_n".into(), "sq_len s_buf + v_n1 * v_n".into(), params.iter().zip(&args));
        assert_eq!(k, "(r 0)");
        assert_eq!(n, "sq_len s_buf + (r 3) * (r 0)");
    }

    #[test]
    fn substitutions_respect_user_identifiers() {
        assert_eq!(
            instantiate("s_reading v_n_read n_reader s_read n_read (sq_len s_read)", "len", "ev"),
            "s_reading v_n_read n_reader (gread ev) (ecount ev) len"
        );
    }
}
