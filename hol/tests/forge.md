Code outside the kernel cannot make a theorem or a compute code except through the kernel's checked functions.

```rust
let code = pel_hol::compute::Code::new(&[], &[], &[]).unwrap();
assert!(code.rules().is_empty());
```

A theorem cannot be built from its parts.

```rust,compile_fail
let t = pel_hol::term::Term::var("p", pel_hol::term::Type::bool()).unwrap();
let _ = pel_hol::thm::Thm(std::rc::Rc::new(todo!()));
```

A compute code cannot be built without `Code::new`.

```rust,compile_fail
let _ = pel_hol::compute::Code { rules: vec![], eqs: vec![], ctors: vec![], have: Default::default(), funs: vec![], heads: Default::default() };
```

The interpreter cannot be called to get a value without a theorem around it.

```rust,compile_fail
let code = pel_hol::compute::Code::new(&[], &[], &[]).unwrap();
let t = pel_hol::term::Term::var("p", pel_hol::term::Type::bool()).unwrap();
let _ = code.eval(&t);
```

A step cannot be turned into a theorem.

```rust,compile_fail
let t = pel_hol::term::Term::var("p", pel_hol::term::Type::bool()).unwrap();
let s = pel_hol::thm::Step::Assume(t);
let _ = pel_hol::thm::Thm::from(s);
```
