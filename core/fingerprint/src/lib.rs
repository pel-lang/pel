use proc_macro::{TokenStream, TokenTree};
use std::path::PathBuf;

fn literal(token: TokenTree) -> String {
    let text = token.to_string();
    let value = text
        .strip_prefix('"')
        .and_then(|t| t.strip_suffix('"'))
        .expect("expected a literal path");
    assert!(value
        .bytes()
        .all(|b| b.is_ascii_alphanumeric() || b"._-/".contains(&b)));
    value.to_owned()
}

#[proc_macro]
pub fn files(input: TokenStream) -> TokenStream {
    let mut fields = input.into_iter().map(literal);
    let base = PathBuf::from(std::env::var_os("CARGO_MANIFEST_DIR").unwrap())
        .join(fields.next().expect("expected a source directory"));
    let mut hash = pel_digest::Hash::new();
    while let Some(name) = fields.next() {
        let path = base.join(fields.next().expect("expected a file"));
        let bytes = std::fs::read(&path).unwrap_or_else(|err| panic!("{}: {err}", path.display()));
        hash.field(name.as_bytes());
        hash.field(&bytes);
    }
    format!("{:?}", hash.finish()).parse().unwrap()
}
