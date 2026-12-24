
define tent b L kid RP WP B gave m = (?v Rd Wr. v < WORD /\ (0 < L ==> load 8 m (b + 256) = v) /\ B = yard b L kid Rd Wr RP WP /\ !j. child B j ==> gave j ==> lap L j <= v);

theorem tent_guard: !b L kid RP WP R W. covers RP R ==> covers WP W ==> (!x. 0 < L ==> b + 256 <= x ==> x < b + 264 ==> ~W x) ==> guards (tent b L kid RP WP) R W
proof
  intro; unfold [guards_def]; split
  { intro; have k "tent b L kid RP WP B gave m" { assumption }; unfold_at k [tent_def]; note q yard_parts "b" "L" "kid" "Rd" "Wr" "RP" "WP"; cases q
    have e1 "all_reads (yard b L kid Rd Wr RP WP) = RP" { assumption }; have e2 "all_writes (yard b L kid Rd Wr RP WP) = WP" { assumption }; have eb "B = yard b L kid Rd Wr RP WP" { assumption }
    rewrite [eb, e1, e2]; split >> assumption }
  { intro; have k "tent b L kid RP WP B gave m" { assumption }; unfold_at k [tent_def]; unfold [tent_def]; exists "v"; exists "Rd"; exists "Wr"; conjs { assumption }
    { intro; have e "load 8 g (b + 256) = load 8 m (b + 256)" { apply load_agree; intro; have y "!x. ~W x ==> g x = m x" { assumption }; apply y; apply h3 >> { assumption | arith } }; rewrite [e]; have y "0 < L ==> load 8 m (b + 256) = v" { assumption }; apply y; assumption }
    { assumption } { assumption } }
qed

define crew_after r b L n a D Rn Wn Good m0 t =
  ?s z y m nf vf. t = Mach s z y (r 30) m nf vf /\ (!j. 15 <= j ==> ~scratch j ==> s j = r j) /\ tide b L n a D Rn Wn Good m0 (\i. T) m;

theorem crew_weaves: !f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv R W words r z y nf vf. world f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv ==> small r ==> r 31 = a + 64 ==> r 0 = b ==> r 1 = words ==> r 2 = n ==> r 3 = fr ==> words < WORD ==> DIV words 16384 = L ==>
  weaves f act (tent b L (kids p kr kz kc kn kv) RP WP) R W (Mach r z y p m0 nf vf) (crew_after r b L n a D Rn Wn Good m0)
proof
  intro; unfold [weaves_def]; intro; have te "tent b L (kids p kr kz kc kn kv) RP WP B gave (memory (Mach r z y p m0 nf vf))" { assumption }; unfold_at te [tent_def, memory_def]
  have wo "world f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv" { assumption }
  have eb "B = yard b L (kids p kr kz kc kn kv) Rd Wr RP WP" { assumption }; have sp "r 31 = a + 64" { assumption }
  have c0 "crewed b L (kids p kr kz kc kn kv) RP WP Rn Wn v 0 0 B blank gave"
  { unfold [crewed_def]; exists "Rd"; exists "Wr"; conjs { assumption } { ext; rewrite [blank_def]; split { intro; absurd } { intro; arith } } { arith } { simp } { assumption } { intro; arith } { assumption } { intro; have no "~blank j" { apply blank_is }; absurd } }
  apply crew_runs "f" "act" "p" "d1" "d2" "ds" "df" "b" "L" "n" "fr" "a" "D" "RP" "WP" "Rn" "Wn" "S" "Good" "m0" "kr" "kz" "kc" "kn" "kv" "homely (tent b L (kids p kr kz kc kn kv) RP WP) (crew_after r b L n a D Rn Wn Good m0)" "v" "words" { assumption }
  { intro; unfold [finishes_def]; intro; have cr "crewed b L (kids p kr kz kc kn kv) RP WP Rn Wn c 0 0 B' blank gave'" { assumption }; unfold_at cr [crewed_def]; have an "anchored b L a r c h" { assumption }; unfold_at an [anchored_def]
    unfold [homely_def]; conjs { simp }
    { rewrite [memory_def]; unfold [tent_def]; exists "c"; exists "Rd'"; exists "Wr'"; conjs >> assumption }
    { unfold [crew_after_def]; exists "s"; exists "z'"; exists "y'"; exists "h"; exists "nf'"; exists "vf'"; conjs { simp }
      { intro; by_cases "j = 31" { have ej "j = 31" { assumption }; have s31 "s 31 = a + 64" { assumption }; rewrite [ej, s31, sp] } { have y "!j. 15 <= j ==> ~scratch j ==> ~(j = 31) ==> s j = r j" { assumption }; apply y >> assumption } } { assumption } } }
  { assumption } { assumption } { assumption } { assumption } { assumption } { assumption } { assumption } { assumption } { assumption } { assumption } { assumption } { assumption }
qed
