use crate::Res;

pub fn on() -> bool {
    std::env::var("PEL_REFLECT").is_ok_and(|v| v == "1") || (crate::sepgen::old_off() && !std::env::var("PEL_REFLECT").is_ok_and(|v| v == "0"))
}

pub fn min() -> usize {
    std::env::var("PEL_REFLECT_MIN").ok().and_then(|v| v.parse().ok()).unwrap_or(64)
}

pub fn report(name: &str, thy: &std::path::Path) {
    if !on() {
        return;
    }
    let out = std::fs::read_to_string(thy.with_extension("out")).unwrap_or_default();
    for l in out.lines().filter(|l| l.starts_with("reflect: ")) {
        println!("  {name}: {l}");
    }
}

const TAGS: [(&str, u128, &[usize]); 32] = [
    ("Movz", 1, &[1, 3]),
    ("Mov", 2, &[1, 2]),
    ("Add", 3, &[1, 2, 3]),
    ("Addi", 4, &[1, 2, 3]),
    ("Sub", 5, &[1, 2, 3]),
    ("Subi", 6, &[1, 2, 3]),
    ("Cmp", 7, &[1, 2]),
    ("Bne", 8, &[3]),
    ("Blo", 9, &[3]),
    ("Bhs", 10, &[3]),
    ("Cbz", 11, &[1, 3]),
    ("Branch", 12, &[3]),
    ("Ldrb", 13, &[1, 2, 3]),
    ("Strb", 14, &[1, 2, 3]),
    ("Ret", 15, &[]),
    ("Blr", 16, &[1]),
    ("Lsr8", 17, &[1, 2]),
    ("Mul", 18, &[1, 2, 3]),
    ("CsetEq", 19, &[1]),
    ("CsetLo", 20, &[1]),
    ("Ldrq", 21, &[1, 2, 3]),
    ("Strq", 22, &[1, 2, 3]),
    ("Ldrx", 23, &[1, 3]),
    ("Strx", 24, &[1, 3]),
    ("Subsp", 25, &[3]),
    ("Addsp", 26, &[3]),
    ("Spadd", 27, &[1, 3]),
    ("Adr", 28, &[1, 3]),
    ("Udiv", 29, &[1, 2, 3]),
    ("Andx", 30, &[1, 2, 3]),
    ("Orr", 31, &[1, 2, 3]),
    ("Eor", 32, &[1, 2, 3]),
];

fn enc(op: &str, args: &[u64]) -> u128 {
    let Some((_, tag, slots)) = TAGS.iter().find(|t| t.0 == op) else { return 0 };
    if slots.len() != args.len() {
        return 0;
    }
    let mut f = [0u128; 4];
    for (s, a) in slots.iter().zip(args) {
        f[*s] = *a as u128;
    }
    if f[1] >= 64 || f[2] >= 64 {
        return 0;
    }
    tag + 64 * f[1] + 4096 * f[2] + 262144 * f[3]
}

fn tree(v: &[(usize, u128)]) -> String {
    match v.len() {
        1 => format!("if k = {} then {} else 0", v[0].0, v[0].1),
        n => {
            let m = n / 2;
            format!("if k < {} then ({}) else ({})", v[m].0, tree(&v[..m]), tree(&v[m..]))
        }
    }
}

fn cases(n: &str, v: &[(usize, u128, String)], path: &[String]) -> String {
    match v.len() {
        1 => {
            let (k, w, ins) = &v[0];
            let yes = match w / 2 {
                0 => "simp []".to_string(),
                d => format!(
                    "have d \"DIV (pel_{n}_cd {k}) 2 = {d}\" {{ compute [pel_{n}_cd_def] }}; have i \"idec {d} = {ins}\" {{ compute [idec_def, itg_def, if1_def, if2_def, if3_def] }}; rewrite [d, i]; intro; conjs >> {{ assumption | arith | simp [] }}"
                ),
            };
            let yes = match w / 2 {
                0 => format!("have d \"DIV (pel_{n}_cd {k}) 2 = 0\" {{ compute [pel_{n}_cd_def] }}; rewrite [d]; {yes}"),
                _ => yes,
            };
            let ps: String = path.iter().map(|p| format!("{p}, ")).collect();
            format!(
                "cases \"k = {k}\" {{ have e \"k = {k}\" {{ assumption }}; rewrite [e]; {yes} }} {{ have ne \"~(k = {k})\" {{ assumption }}; have nz \"~(DIV (pel_{n}_cd k) 2 = 0)\" {{ assumption }}; simp_keep nz [pel_{n}_cd_def, {ps}ne] }}"
            )
        }
        len => {
            let m = len / 2;
            let p = format!("p{}", path.len());
            let mut more = path.to_vec();
            more.push(p.clone());
            format!(
                "cases \"k < {b}\"\n  {{ have {p} \"k < {b}\" {{ assumption }}; {} }}\n  {{ have {p} \"~(k < {b})\" {{ assumption }}; {} }}",
                cases(n, &v[..m], &more),
                cases(n, &v[m..], &more),
                b = v[m].0
            )
        }
    }
}

pub fn defs(n: &str, code: &[(String, Vec<u64>)], stops: &[usize]) -> Res<String> {
    if code.is_empty() {
        return Err("reflect: no code".into());
    }
    let mut v = vec![];
    for (i, (op, args)) in code.iter().enumerate() {
        let k = 4 * i;
        let ins = match args.is_empty() {
            true => op.clone(),
            false => format!("{op} {}", args.iter().map(|a| a.to_string()).collect::<Vec<_>>().join(" ")),
        };
        v.push((k, 2 * enc(op, args) + stops.contains(&k) as u128, ins));
    }
    let vals: Vec<(usize, u128)> = v.iter().map(|x| (x.0, x.1)).collect();
    let typed: String = (0..16).map(|i| format!(" (x{i}:num) (t{i}:sx)")).collect::<String>()
        + " (zk:num) (zt:sx) (ck:num) (ct:sx) (ngk:num) (ngt:sx) (ovk:num) (ovt:sx)"
        + &(0..4).map(|j| format!(" (c{j}:num) (b{j}:sx) (l{j}:sx) (q{j}:sx)")).collect::<String>()
        + " (kn:sx)";
    let plain: String = (0..16).map(|i| format!(" x{i} t{i}")).collect::<String>() + " zk zt ck ct ngk ngt ovk ovt" + &(0..4).map(|j| format!(" c{j} b{j} l{j} q{j}")).collect::<String>() + " kn";
    Ok(format!(
        "define pel_{n}_cd k = {};\n\n\
         define pel_{n}_run n w k{typed} = srun n pel_{n}_cd w k{plain};\n\n\
         theorem pel_{n}_cok: !f q. installed pel_{n}_code f q ==> q + pel_{n}_size < WORD ==> cok f q pel_{n}_cd\n\
         proof\n  \
         intro\n  \
         have t \"installed pel_{n}_code f q\" {{ assumption }}\n  \
         unfold_at t [pel_{n}_code_def, installed_def, add_assoc]\n  \
         have sz \"q + pel_{n}_size < WORD\" {{ assumption }}\n  \
         unfold_at sz [pel_{n}_size_def]\n  \
         unfold [cok_def]; intro\n  \
         {}\n\
         qed\n\n",
        tree(&vals),
        cases(n, &v, &[])
    ))
}
