POWERS = [
    2048,
    4096,
    8192,
    16384,
    32768,
    65536,
    131072,
    524288,
    2097152,
    4194304,
    8388608,
    16777216,
    33554432,
    67108864,
    536870912,
    1073741824,
    2147483648,
]
WORDS = [
    ("stops_ldapr", 0xF8BFC000),
    ("stops_ldapr_w", 0xB8BFC000),
    ("stops_stlr", 0xC89FFC00),
    ("stops_stlr_w", 0x889FFC00),
]
print("""define is_ldapr w = ((DIV w 1024 = 4075504 \\/ DIV w 1024 = 3026928) /\\ MOD (DIV w 32) 32 < 31 /\\ MOD w 32 < 31);

define is_stlr w = ((DIV w 1024 = 3287039 \\/ DIV w 1024 = 2238463) /\\ MOD (DIV w 32) 32 < 31);
""")
for name, base in WORDS:
    k = base >> 10
    print(
        f'theorem {name}: !w. DIV w 1024 = {k} ==> decode w = Undefined\nproof\n  intro\n  have pk "0 < 1024" {{ arith }}; note dm div_mod "w" "1024"; cases dm'
    )
    print(
        f'  have b "MOD w 1024 < 1024" {{ assumption }}\n  obtain "?r. w = {k * 1024} + r /\\ r < 1024" {{ exists "MOD w 1024"; split {{ arith }} {{ assumption }} }}'
    )
    print(
        '  have we "w = %d + r" { assumption }; have rb "r < 1024" { assumption }'
        % (k * 1024)
    )
    facts = ["h1"]
    for p in POWERS:
        q, m = divmod(k * 1024, p)
        print(
            f'  have d{p} "DIV w {p} = {q}" {{ have z "DIV w {p} = {q} /\\ MOD w {p} = {m} + r" {{ apply div_is {{ arith }} {{ arith }} }}; cases z; assumption }}'
        )
        facts.append(f"d{p}")
    for c, v in (("DIV w 32", 81066175), ("DIV w 32", 81066303), ("w", 3596551104), ("w", 3573751839)):
        print(
            f'  have n{v} "{c} = {v} <=> F" {{ split {{ intro; arith }} {{ intro; absurd }} }}'
        )
        facts.append(f"n{v}")
    print(
        "  clear h2 h3 h4 h5 we rb b\n  rewrite [decode_def]\n  rewrite [n81066175, n81066303, n3596551104, n3573751839]\n  simp [h1, %s]\nqed\n"
        % ", ".join(facts[1:-3])
    )
print("""theorem ldapr_stops: !w. is_ldapr w ==> decode w = Undefined
proof
  intro; unfold_at h1 [is_ldapr_def]; have o "DIV w 1024 = 4075504 \\/ DIV w 1024 = 3026928" { assumption }
  cases o { apply stops_ldapr; assumption } { apply stops_ldapr_w; assumption }
qed

theorem stlr_stops: !w. is_stlr w ==> decode w = Undefined
proof
  intro; unfold_at h1 [is_stlr_def]; have o "DIV w 1024 = 3287039 \\/ DIV w 1024 = 2238463" { assumption }
  cases o { apply stops_stlr; assumption } { apply stops_stlr_w; assumption }
qed

theorem door_stops: !f lo hi p. ~(lo <= p /\\ p + 4 <= hi) ==> within lo hi f p = Undefined
proof intro; unfold [within_def]; simp [h1] qed""")
