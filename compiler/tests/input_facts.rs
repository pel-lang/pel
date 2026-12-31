pub mod support;

use pel_compiler::{arm64, build, contracts, object::Object};

const LOOKUP: &str = r#"
    fn lower(x:&[usize], key:usize) -> usize
        requires forall k in 1..x.len(): x[k-1] <= x[k]
    {
        for i in 0..x.len() { if x[i]>=key { return i; } }
        return x.len();
    }

    pub fn sum(keys:&[usize], x:&[usize]) -> usize
        requires forall j in 1..x.len(): x[j-1] <= x[j]
        ensures keys.len() == 0 ==> result == 0
    {
        let mut answer = 0;
        for i in 0..keys.len() {
            answer = answer.wrapping_add(lower(x,keys[i]));
        }
        return answer;
    }

    pub fn other(x:&[usize], y:&[usize], key:usize) -> usize
        requires x.len() == y.len(), forall j in 1..x.len(): x[j-1] <= x[j]
    {
        return lower(y,key);
    }

    pub fn claimed(x:&[usize], key:usize) -> usize
        ensures forall j in 1..x.len(): x[j-1] <= x[j]
    {
        for i in 0..x.len() { if x[i]>=key { return i; } }
        return x.len();
    }
"#;

fn options() -> arm64::Options<'static> {
    arm64::Options {
        linux: cfg!(target_os = "linux"),
        ranges: true,
        ..Default::default()
    }
}

fn words<'a>(image: &'a Object, name: &str) -> impl Iterator<Item = u32> + 'a {
    let f = image.functions.iter().find(|f| f.name == name).unwrap();
    image.text[f.offset..f.offset + f.size]
        .as_chunks::<4>()
        .0
        .iter()
        .copied()
        .map(u32::from_le_bytes)
}

#[test]
fn reuse_an_input_check_only_for_the_original_view() {
    let m = build(LOOKUP).unwrap();
    let routine = &m.graphs[m.find("sum").unwrap()];
    let page = contracts::page(routine, 0).unwrap();
    assert!(page.contains("forall j in 1..x.len()"), "{page}");
    let opts = options();
    let fast = arm64::compile(&m, &opts).unwrap();
    let base = arm64::compile_without_search(&m, &opts).unwrap();
    let halves = |op: u32| op & 0xfffffc00 == 0xd341fc00;
    assert!(words(&fast, "sum").any(halves));
    assert!(!words(&fast, "claimed").any(halves));
    assert!(!words(&base, "sum").any(halves));
    let traps = |obj: &Object| words(obj, "sum").filter(|&x| x == 0xd4200000).count();
    assert!(traps(&fast) > 0 && traps(&fast) < traps(&base));
    for obj in [base, fast] {
        support::run(
            &obj,
            r#"
W sum(const W*,W,const W*,W);
W claimed(const W*,W,W);
W other(const W*,W,const W*,W,W);
int main(void) {
    W x[261], y[261], keys[]={11,0,1,1,7,22,37,81,82,83,UINT64_MAX};
    W count=sizeof keys/sizeof keys[0];
    for(W n=0;n<=261;n++) {
        if(n) x[n-1]=n/3;
        W wanted=0;
        for(W i=0;i<count;i++) {
            W j=0;
            while(j<n && x[j]<keys[i]) j++;
            wanted+=j;
        }
        if(sum(keys,count,x,n)!=wanted || sum(NULL,0,x,n)) return 1;
    }
    for(W i=0;i<261;i++) y[i]=i;
    y[2]=42;
    if(claimed(y,261,42)!=2) return 2;
    signal(SIGTRAP,trapped);
    other(x,261,y,261,0);
    return 3;
}
"#,
        );
    }
}

#[test]
fn check_the_range_in_order_before_the_body_and_keep_explicit_entry_modes() {
    let m = build(
        r#"
        pub fn limit(a:&[u8], lo:usize, hi:usize) -> (usize,error)
            requires forall j in lo..hi: a[j] < 8
        {
            return (hi,0);
        }
    "#,
    )
    .unwrap();
    for ranges in [false, true] {
        for assume_inputs in [false, true] {
            let obj = arm64::compile(
                &m,
                &arm64::Options {
                    ranges,
                    assume_inputs,
                    ..options()
                },
            )
            .unwrap();
            if assume_inputs {
                support::function(&obj, "limit", false, &[]);
                continue;
            }
            support::run(
                &obj,
                r#"
typedef struct { W value,error; } Result;
Result limit(const uint8_t*,W,W,W);
int main(void) {
    const uint8_t a[]={1,4,3,7,9};
    if(limit(NULL,0,UINT64_MAX,4).value!=4) return 1;
    if(limit(a,5,1,4).value!=4) return 2;
    if(limit(a,3,0,6).error!=34) return 3;
    signal(SIGTRAP,trapped);
    limit(a,5,0,6);
    return 4;
}
"#,
            );
        }
    }
}

#[test]
fn an_assumed_input_is_not_a_checked_input_at_an_internal_call() {
    let m = build(
        r#"
        fn inner(a:&[u8], n:usize) -> (usize,error)
            requires forall k in 0..n: a[k] < 8
        {
            return (n,0);
        }
        pub fn outer(a:&[u8], n:usize) -> (usize,error)
            requires forall i in 0..n: a[i] < 8
        {
            return (inner(a,n)?,0);
        }
    "#,
    )
    .unwrap();
    let opts = arm64::Options {
        assume_inputs: true,
        ..options()
    };
    for obj in [
        arm64::compile(&m, &opts).unwrap(),
        arm64::compile_without_search(&m, &opts).unwrap(),
    ] {
        support::run(
            &obj,
            r#"
typedef struct { W value,error; } Result;
Result outer(const uint8_t*,W,W);
int main(void) {
    const uint8_t a[]={1,2};
    if(outer(a,2,2).value!=2) return 1;
    if(outer(a,2,3).error!=34) return 2;
    return 0;
}
"#,
        );
    }
}

#[test]
fn changed_predicates_change_cached_code() {
    let mut cache = arm64::Cache::default();
    let mut previous = None;
    let opts = options();
    for term in ["<=", ">=", "<="] {
        let code = LOOKUP.replace("x[j-1] <= x[j]", &format!("x[j-1] {term} x[j]"));
        let m = build(&code).unwrap();
        let expected = arm64::emit(&m, &opts).unwrap();
        let value = cache.emit(&m, &opts).unwrap();
        assert_eq!(value.object, expected);
        if let Some(prev) = previous {
            assert_ne!(value.object, prev);
        }
        previous = Some(value.object);
        let next = cache.emit(&m, &opts).unwrap();
        assert_eq!(next.reused, next.total);
    }
}

#[test]
fn an_input_quantifier_cannot_claim_a_result_or_move_a_check_into_an_expression() {
    for expr in [
        "forall j in 0..n: j==result",
        "forall j in 0..n: old(j)==j",
        "forall n in 0..n: n>0",
        "forall j in 0..n: j+1",
        "n==0 || (forall j in 0..n: j<n)",
        "forall j in 0..n: j<n, j<n",
    ] {
        let code = format!("pub fn ask(n:usize) -> usize requires {expr} {{return n;}}");
        assert!(build(&code).is_err(), "{expr}");
    }
}

#[test]
fn an_earlier_test_can_discharge_a_weaker_contract_only_on_its_success_path() {
    let src = r#"
        fn find(rows:&[u32], key:usize) -> usize
            requires forall j in 1..rows.len(): rows[j-1]<=rows[j]
        {
            for i in 0..rows.len() { if rows[i]==key {return i;} }
            return rows.len();
        }

        pub fn lookup(keys:&[u32], q:&[u32]) -> (usize,error) {
            for i in 1..keys.len() {
                if keys[i-1]>=keys[i] { return (i,17); }
            }
            let mut total = 0;
            for j in 0..q.len() {
                let pos=find(keys,q[j]);
                if pos==keys.len() { return (j,2); }
                total=total+pos;
            }
            return (total,0);
        }

        pub fn optional(keys:&[u32], key:usize, validate:usize) -> usize {
            if validate!=0 {
                for i in 1..keys.len() { if keys[i-1]>=keys[i] {return i;} }
            }
            return find(keys,key);
        }
    "#;
    let m = build(src).unwrap();
    let obj = arm64::compile(&m, &options()).unwrap();
    let traps = |name| words(&obj, name).any(|x| x == 0xd4200000);
    assert!(!traps("lookup"));
    assert!(traps("optional"));
    assert!(words(&obj, "lookup").any(|op| op & 0xffc00000 == 0x3dc00000));
    assert!(words(&obj, "lookup").any(|op| op & 0xfffffc00 == 0xd341fc00));
    for image in [arm64::compile_without_search(&m, &options()).unwrap(), obj] {
        support::run(
            &image,
            r#"
typedef struct { W value,error; } Result;
Result lookup(const uint32_t*,W,const uint32_t*,W);
W optional(const uint32_t*,W,W,W);
int main(void) {
    uint32_t x[131], q[]={130,0,120,1,20};
    for(W i=0;i<131;i++) x[i]=i;
    Result r=lookup(x,131,q,5);
    if(r.value!=271 || r.error) return 1;
    r=lookup(x,125,q,5);
    if(r.value!=0 || r.error!=2) return 2;
    for(W k=1;k<131;k++) {
        x[k]=x[k-1];
        r=lookup(x,131,q,5);
        if(r.value!=k || r.error!=17) return 3;
        x[k]=k;
    }
    x[66]=3;
    if(optional(x,131,0,1)!=66) return 4;
    signal(SIGTRAP,trapped);
    optional(x,131,0,0);
    return 5;
}
"#,
        );
    }
}

#[test]
fn a_weak_order_does_not_establish_a_strict_order() {
    let m = build(
        r#"
        fn last(x:&[u8]) -> usize
            requires forall j in 1..x.len(): x[j-1]<x[j]
        {return x.len();}
        pub fn checked(x:&[u8]) -> usize {
            for i in 1..x.len() { if x[i]<x[i-1] {return i;} }
            return last(x);
        }
    "#,
    )
    .unwrap();
    let image = arm64::compile(&m, &options()).unwrap();
    support::run(
        &image,
        r#"
W checked(const uint8_t*,W);
int main(void) {
    uint8_t values[192];
    for(W i=0;i<192;i++) values[i]=i;
    if(checked(values,192)!=192) return 1;
    values[95]=94;
    signal(SIGTRAP,trapped);
    checked(values,192);
    return 2;
}
"#,
    );
}

#[test]
fn shared_inputs_survive_writes_to_separate_outputs() {
    let m = build(
        r#"
        fn past(x:&[usize], k:usize) -> usize
            requires forall j in 1..x.len(): x[j-1] <= x[j]
        {
            for i in 0..x.len() { if x[i]>k { return i; } }
            return x.len();
        }

        pub fn classify(x:&[usize], q:&[usize], out:&mut [usize]) -> error {
            for j in 1..x.len() {
                if x[j]<x[j-1] { return 22; }
            }
            for i in 0..q.len() {
                if q[i]==199 {return 7;}
                out[i]=past(x,q[i]);
            }
            return 0;
        }

        pub fn changed(x:&mut [usize]) -> (usize,error) {
            for j in 1..x.len() {
                if x[j]<x[j-1] { return (0,22); }
            }
            x[0]=91;
            return (past(x,0),0);
        }
    "#,
    )
    .unwrap();
    let fast = arm64::compile(&m, &options()).unwrap();
    let base = arm64::compile_without_search(&m, &options()).unwrap();
    support::function(&fast, "classify", false, &[]);
    support::function(&fast, "changed", true, &[]);
    assert!(words(&fast, "classify").any(|v| v & 0xfffffc00 == 0xd341fc00));
    for obj in [base, fast] {
        support::run(
            &obj,
            r#"
typedef struct { W value,error; } Pair;
W classify(const W*,W,const W*,W,W*,W);
Pair changed(W*,W);
int main(void) {
    W x[97],q[]={5,0,16,60,0,199},out[6];
    W want[]={12,2,34,97,2};
    for(W i=0;i<97;i++) x[i]=i/2;
    for(W n=0;n<=6;n++) {
        for(W i=0;i<6;i++) out[i]=777;
        if(classify(x,97,q,6,out,n)!=(n<5?34:7)) return 1;
        for(W i=0;i<6;i++) {
            W v=i<n && i<5 ? want[i] : 777;
            if(out[i]!=v) return 2;
        }
    }
    x[57]=0;
    out[0]=777;
    if(classify(x,97,q,6,out,6)!=22 || out[0]!=777) return 3;
    x[57]=57/2;
    signal(SIGTRAP,trapped);
    changed(x,97);
    return 4;
}
"#,
        );
    }
}

const RETAINED: &str = r#"
    pub fn rank(x:&[usize], key:usize) -> usize
        requires forall k in 1..x.len(): x[k-1] <= x[k]
    {
        for i in 0..x.len() { if x[i]>key { return i; } }
        return x.len();
    }

    pub fn lookup(x:&[usize], key:usize) -> usize {
        for j in 1..x.len() { if x[j] < x[j-1] { return 901; } }
        return rank(x,key);
    }

    fn main() -> error {
        let mut x = local_array[usize](4);
        x[1]=6;
        x[2]=6;
        x[3]=11;
        if lookup(x, 6) != 3 { return 1; }
        return 0;
    }
"#;

fn retained() -> arm64::Options<'static> {
    static KEEP: std::sync::LazyLock<[String; 1]> =
        std::sync::LazyLock::new(|| ["rank".to_owned()]);
    arm64::Options {
        entry: Some("main"),
        keep_calls: &*KEEP,
        ..options()
    }
}

#[test]
fn checked_callers_can_use_a_separate_entry_without_changing_the_public_abi() {
    let module = build(RETAINED).unwrap();
    let mut fast = arm64::compile(&module, &retained()).unwrap();
    support::function(&fast, "rank", true, &[]);
    support::function(&fast, "pel_body_rank", false, &[]);
    assert!(fast.relocations.iter().any(|r| r.name == "pel_body_rank"));
    assert!(!fast.relocations.iter().any(|r| r.name == "rank"));
    fast.functions
        .iter_mut()
        .find(|f| f.name == "main")
        .unwrap()
        .name = "app_entry".into();
    support::run(
        &fast,
        r#"
W rank(const W*,W,W);
W lookup(const W*,W,W);
W app_entry(void);
int main(void) {
    W x[377];
    if(app_entry()) return 1;
    for(W n=0;n<=377;n++) {
        if(n) x[n-1]=n/5;
        for(W k=0;k<=80;k++) {
            W expected=0;
            while(expected<n && x[expected]<=k) expected++;
            if(lookup(x,n,k)!=expected || rank(x,n,k)!=expected) return 2;
        }
    }
    x[376]=0;
    if(lookup(x,377,1)!=901) return 3;
    signal(SIGTRAP,trapped);
    rank(x,377,1);
    return 4;
}
"#,
    );
}

#[test]
fn every_caller_must_establish_the_same_fact_even_after_a_cache_hit() {
    let options = retained();
    let mut cache = arm64::Cache::default();
    let edited = RETAINED.replace(
        "if lookup(x, 6)",
        "if rank(x, 0) > 0 { return 2; } if lookup(x, 6)",
    );
    let other = RETAINED.replace("x[j] < x[j-1]", "x[j] > x[j-1]");
    for (source, search, worker) in [
        (RETAINED, true, true),
        (edited.as_str(), true, false),
        (RETAINED, true, true),
        (other.as_str(), true, false),
        (RETAINED, false, false),
        (RETAINED, true, true),
    ] {
        let module = build(source).unwrap();
        let fresh = arm64::program(&module, &options, !search).unwrap();
        assert_eq!(fresh.entries.contains_key("rank"), worker);
        assert_eq!(fresh.direct.contains_key("rank"), !worker);
        assert_eq!(fresh.direct.contains_key("pel_body_rank"), worker);
        for _ in 0..2 {
            let emitted = if search {
                cache.emit(&module, &options)
            } else {
                cache.emit_without_search(&module, &options)
            }
            .unwrap();
            assert_eq!(fresh.object, emitted.object);
            assert_eq!(fresh.direct, emitted.direct);
            assert_eq!(fresh.entries, emitted.entries);
        }
    }
}

#[test]
fn ordered_local_view_survives_independent_output_and_fallible_diagnostics() {
    let source = r#"
        fn locate(levels:&[u16], limit:usize) -> usize
            requires forall p in 1..levels.len(): levels[p] <= levels[p-1]
        {
            for i in 0..levels.len() {
                if levels[i] <= limit { return i; }
            }
            return levels.len();
        }

        fn put(out:&mut [usize], index:usize, value:usize) -> error {
            out[index]=value;
            return 0;
        }

        pub fn classify(raw:&[u8], limits:&[usize], out:&mut [usize]) -> error with io {
            let levels=le_view[u16](raw)?;
            for k in 1..levels.len() {
                if levels[k-1] < levels[k] {
                    put(out,0,k)?;
                    return 51;
                }
            }
            for j in 0..limits.len() {
                let index=locate(levels,limits[j]);
                put(out,j,index)?;
            }
            return 0;
        }
    "#;
    let module = build(source).unwrap();
    let fast = arm64::compile(&module, &options()).unwrap();
    let plain = arm64::compile_without_search(&module, &options()).unwrap();
    assert!(!words(&fast, "classify").any(|op| op == 0xd4200000));
    assert!(words(&fast, "classify").any(|op| op & 0xfffffc00 == 0xd341fc00));
    for image in [plain, fast] {
        support::run(
            &image,
            r#"
W classify(const uint16_t*,W,const W*,W,W*,W);
int main(void) {
    uint16_t levels[197];
    W keys[]={0,UINT64_MAX,65536,65535,65534,65534,65530,65500,1};
    W count=sizeof keys/sizeof keys[0], out[9];
    for(W n=0;n<=197;n++) {
        if(n) levels[n-1]=65535-(n-1)/3;
        if(classify(levels,2*n,keys,count,out,count)) return 1;
        for(W i=0;i<count;i++) {
            W j=0;
            while(j<n && levels[j]>keys[i]) j++;
            if(out[i]!=j) return 2;
        }
        if(classify(levels,2*n,keys,count,out,4)!=34) return 3;
    }
    if(classify(levels,393,keys,count,out,count)!=22) return 4;
    for(W k=1;k<197;k++) {
        uint16_t old=levels[k-1];
        levels[k-1]=0;
        out[0]=out[1]=777;
        if(classify(levels,394,keys,count,out,count)!=51 || out[0]!=k || out[1]!=777) return 5;
        if(classify(levels,394,keys,count,out,0)!=34) return 6;
        levels[k-1]=old;
    }
    return 0;
}
"#,
        );
    }
}

fn worker(source: &str) -> bool {
    let module = build(source).unwrap();
    arm64::program(&module, &retained(), false)
        .unwrap()
        .entries
        .contains_key("rank")
}

#[test]
fn only_a_completed_order_check_can_establish_the_fact() {
    let source = RETAINED
        .replace(
            "for j in 1..x.len()",
            "let table=x[..]; for j in 1..table.len()",
        )
        .replace("x[j] < x[j-1]", "table[j-1] > table[j]")
        .replace("rank(x,key)", "rank(table,key)");
    let failure = "return 901;";
    assert!(worker(&source));
    assert!(worker(
        &source.replace(failure, "if key==1 {return 22;} return 901;")
    ));
    for action in [
        "break;",
        "if key!=0 {return 22;} break;",
        "let ignored=key.wrapping_add(j); continue;",
        "if key==0 {continue;} return 22;",
    ] {
        let altered = source.replace(failure, action);
        assert!(!worker(&altered), "{altered}");
    }
    for altered in [
        source.replace("1..table.len()", "2..table.len()"),
        source.replace("table[j-1] > table[j]", "table[j-1] < table[j]"),
        source.replace("rank(table,key)", "rank(x,key)"),
        source
            .replace("for j", "if key>0 { for j")
            .replace("return rank", "} return rank"),
    ] {
        assert!(!worker(&altered), "{altered}");
    }
}

#[test]
fn storage_changes_on_backedges_invalidate_local_order() {
    let source = RETAINED
        .replace("lookup(x:&[usize]", "lookup(x:&mut [usize]")
        .replace(
            "for j in 1..x.len()",
            "let a=x[..2]; let mut b=x[2..]; for j in 1..a.len()",
        )
        .replace("x[j] < x[j-1]", "a[j] < a[j-1]")
        .replace(
            "return rank(x,key);",
            "let mut n=0; for i in 0..2 {n=n.wrapping_add(rank(a,key));} return n;",
        );
    assert!(worker(&source));
    assert!(worker(&source.replace("for j", "b[0]=0; for j")));
    assert!(!worker(&source.replace("let mut n", "b[0]=0; let mut n")));
    assert!(!worker(
        &source.replace("rank(a,key));", "rank(a,key)); b[0]=0;")
    ));
    let alias = source.replace("let mut n", "x[0]=99; let mut n");
    let message = build(&alias).unwrap_err();
    assert!(message.contains("conflicts with live view"), "{message}");
}

#[test]
fn public_reader_specialization_preserves_the_export_and_the_failure_path() {
    let source = r#"
        pub fn rank(x:&[u32], key:usize) -> usize
            requires forall j in 1..x.len(): x[j-1]<=x[j]
        {
            for j in 0..x.len() { if x[j]>=key {return j;} }
            return x.len();
        }
        fn main() -> error {
            let mut store=local_array[u32](5);
            store[1]=6;
            store[2]=6;
            store[3]=7;
            store[4]=9;
            let values=store[..];
            for i in 1..values.len() {
                if values[i]<values[i-1] {return 37;}
            }
            if rank(values,6)!=1 {return 38;}
            return 0;
        }
    "#;
    let opts = arm64::Options {
        entry: Some("main"),
        ..options()
    };
    let bad = source.replace("store[4]=9", "store[4]=1");
    for (text, trap, result) in [
        (source.to_owned(), false, 0),
        (bad.clone(), false, 1),
        (bad.replace("return 37;", "break;"), true, 0),
    ] {
        let module = build(&text).unwrap();
        let main = module.graphs[module.entry("main").unwrap()].symbol();
        let mut fast = arm64::compile(&module, &opts).unwrap();
        support::function(&fast, "rank", true, &[]);
        assert!(!fast.relocations.iter().any(|r| r.name == "rank"));
        assert_eq!(words(&fast, main).any(|op| op == 0xd4200000), trap);
        fast.functions
            .iter_mut()
            .find(|f| f.name == "main")
            .unwrap()
            .name = "app_entry".into();
        support::run(
            &fast,
            &format!(
                r#"
W app_entry(void);
int main(void) {{
    if ({}) signal(SIGTRAP,trapped);
    W actual=app_entry();
    return {} || actual!={result};
}}
"#,
                u8::from(trap),
                u8::from(trap)
            ),
        );
    }
}
