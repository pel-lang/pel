define told b fr r h = (load 8 h (b + r * 131072 + 512) = r /\ load 8 h (b + r * 131072 + 520) = fr);

define tide b L n a D (Rn:num -> num -> bool) (Wn:num -> num -> bool) (Good:num -> (num -> num) -> bool) m0 (done:num -> bool) h =
  ((!i. i < n ==> done i ==> Good i h) /\ (!i x. i < n ==> ~done i ==> Rn i x \/ Wn i x ==> h x = m0 x) /\
   (!x. (!i. i < n ==> ~Wn i x) ==> ~bench a D x ==> ~plot b L x ==> h x = m0 x) /\ (!x. (m0:num -> num) x < 256 ==> h x < 256));

define local_good n (Rn:num -> num -> bool) (Wn:num -> num -> bool) (Good:num -> (num -> num) -> bool) =
  !i g h. i < n ==> Good i g ==> (!x. Rn i x \/ Wn i x ==> h x = g x) ==> Good i h;

define kids p (kr:num -> num -> num) (kz:num -> bool) (kc:num -> bool) (kn:num -> bool) (kv:num -> bool) j = Mach (kr j) (kz j) (kc j) (p + 228) (\q:num. 0) (kn j) (kv j);

define resign act (j:num) = waited act;

define steady j = (16 <= j /\ ~scratch j);

define world f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv =
  (decent f act /\ p + 288 < WORD /\ crew_open f p /\ crew_give f d1 p /\ crew_own f p /\ crew_take f d2 p /\ crew_close f p /\ crew_kid f p /\
   act (p + 116) = Last 8 T 1 9 /\ act (p + 192) = First 8 1 8 9 /\ act (p + 228) = First 8 1 8 1 /\ act (p + 280) = Last 8 T 0 9 /\
   WADD (p + 96) d1 = ds /\ WADD (p + 172) d2 = df /\ act ds = Call steady T 8192 /\ act df = Call steady T 8192 /\
   site b L n fr a D RP WP Rn Wn /\ run_good f (p + 288) n fr S Rn Wn Good m0 /\ S <= 98272 /\ S <= D /\ local_good n Rn Wn Good /\
   (!j. 0 < j ==> kid_state b L p kr act j) /\ (kz:num -> bool) = kz /\ (kc:num -> bool) = kc /\ (kn:num -> bool) = kn /\ (kv:num -> bool) = kv /\ (!x. plot b L x \/ bench a D x ==> m0 x < 256));

theorem world_site: !f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv. world f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv ==> site b L n fr a D RP WP Rn Wn
proof intro; unfold_at h1 [world_def]; assumption qed

theorem tide_same: !f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv done h g. world f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv ==> tide b L n a D Rn Wn Good m0 done h ==> (!x. ~bench a D x ==> ~plot b L x ==> g x = h x) ==> (!x. h x < 256 ==> g x < 256) ==> tide b L n a D Rn Wn Good m0 done g
proof
  intro; have st "site b L n fr a D RP WP Rn Wn" { apply world_site "f" "act" "p" "d1" "d2" "ds" "df" "b" "L" "n" "fr" "a" "D" "RP" "WP" "Rn" "Wn" "S" "Good" "m0" "kr" "kz" "kc" "kn" "kv"; assumption }; unfold_at st [site_def]
  have lg "local_good n Rn Wn Good" { have z "world f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv" { assumption }; unfold_at z [world_def]; assumption }; unfold_at lg [local_good_def]
  have off "!i x. i < n ==> Rn i x \/ Wn i x ==> g x = h x"
  { intro; have y "!i x. i < n ==> Rn i x \/ Wn i x ==> RP x /\ ~plot b L x /\ ~bench a D x" { assumption }; have r "RP x /\ ~plot b L x /\ ~bench a D x" { apply y "i" >> assumption }; cases r; apply h3 >> assumption }
  unfold_at h2 [tide_def]; unfold [tide_def]; conjs
  { intro; have y "!i g h. i < n ==> Good i g ==> (!x. Rn i x \/ Wn i x ==> h x = g x) ==> Good i h" { assumption }; apply y "i" "h" { assumption } { have z "!i. i < n ==> done i ==> Good i h" { assumption }; apply z >> assumption } { intro; apply off "i" >> assumption } }
  { intro; have e "g x = h x" { apply off "i" >> assumption }; rewrite [e]; have z "!i x. i < n ==> ~done i ==> Rn i x \/ Wn i x ==> h x = m0 x" { assumption }; apply z "i" >> assumption }
  { intro; have e "g x = h x" { apply h3 >> assumption }; rewrite [e]; have z "!x. (!i. i < n ==> ~Wn i x) ==> ~bench a D x ==> ~plot b L x ==> h x = m0 x" { assumption }; apply z >> assumption }
  { intro; have y1 "!x. h x < 256 ==> g x < 256" { assumption }; have y2 "!x. m0 x < 256 ==> h x < 256" { assumption }; apply y1; apply y2; assumption }
qed

theorem tide_part: !f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv done d2x h g k. world f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv ==> tide b L n a D Rn Wn Good m0 done h ==> k < n ==> ~done k ==> Good k g ==> (!x. ~Wn k x ==> ~bench a D x ==> ~plot b L x ==> g x = h x) ==> (!x. h x < 256 ==> g x < 256) ==>
  (!i. i < n ==> (d2x i <=> done i \/ i = k)) ==> tide b L n a D Rn Wn Good m0 d2x g
proof
  intro; have st "site b L n fr a D RP WP Rn Wn" { apply world_site "f" "act" "p" "d1" "d2" "ds" "df" "b" "L" "n" "fr" "a" "D" "RP" "WP" "Rn" "Wn" "S" "Good" "m0" "kr" "kz" "kc" "kn" "kv"; assumption }; unfold_at st [site_def]
  have lg "local_good n Rn Wn Good" { have z "world f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv" { assumption }; unfold_at z [world_def]; assumption }; unfold_at lg [local_good_def]
  have off "!i x. i < n ==> ~(i = k) ==> Rn i x \/ Wn i x ==> g x = h x"
  { intro; have y "!i x. i < n ==> Rn i x \/ Wn i x ==> RP x /\ ~plot b L x /\ ~bench a D x" { assumption }; have r "RP x /\ ~plot b L x /\ ~bench a D x" { apply y "i" >> assumption }; cases r
    have nw "~Wn k x" { intro; have q "!i k x. i < n ==> k < n ==> ~(i = k) ==> Wn i x ==> ~Rn k x /\ ~Wn k x" { assumption }; have q2 "~Rn i x /\ ~Wn i x" { apply q "k" "i" { assumption } { assumption } { intro; have e "k = i" { assumption }; have e2 "i = k" { rewrite [e] }; absurd } { assumption } }; cases q2
      have two "Rn i x \/ Wn i x" { assumption }; cases two >> absurd }
    apply h6 >> assumption }
  have eq "!i. i < n ==> (d2x i <=> done i \/ i = k)" { assumption }
  unfold_at h2 [tide_def]; unfold [tide_def]; conjs
  { intro; by_cases "i = k" { have e "i = k" { assumption }; rewrite [e]; assumption }
    { have q "d2x i <=> done i \/ i = k" { apply eq; assumption }; have dd "d2x i" { assumption }; unfold_at dd [q]; have d3 "done i" { have two "done i \/ i = k" { assumption }; cases two { assumption } { absurd } }
      have y "!i g h. i < n ==> Good i g ==> (!x. Rn i x \/ Wn i x ==> h x = g x) ==> Good i h" { assumption }; apply y "i" "h" { assumption } { have z "!i. i < n ==> done i ==> Good i h" { assumption }; apply z >> assumption } { intro; apply off "i" >> assumption } } }
  { intro; have q "d2x i <=> done i \/ i = k" { apply eq; assumption }; have dd "~d2x i" { assumption }; have nk "~(i = k)" { intro; have yes "d2x i" { rewrite [q]; right; assumption }; absurd }
    have nd "~done i" { intro; have yes "d2x i" { rewrite [q]; left; assumption }; absurd }
    have e "g x = h x" { apply off "i" >> assumption }; rewrite [e]; have z "!i x. i < n ==> ~done i ==> Rn i x \/ Wn i x ==> h x = m0 x" { assumption }; apply z "i" >> assumption }
  { intro; have nw "~Wn k x" { have y "!i. i < n ==> ~Wn i x" { assumption }; apply y; assumption }
    have e "g x = h x" { apply h6 >> assumption }; rewrite [e]; have z "!x. (!i. i < n ==> ~Wn i x) ==> ~bench a D x ==> ~plot b L x ==> h x = m0 x" { assumption }; apply z >> assumption }
  { intro; have y1 "!x. h x < 256 ==> g x < 256" { assumption }; have y2 "!x. m0 x < 256 ==> h x < 256" { assumption }; apply y1; apply y2; assumption }
qed

theorem tide_eq: !b L n a D Rn Wn Good m0 d1x d2x h. tide b L n a D Rn Wn Good m0 d1x h ==> (!i. i < n ==> (d2x i <=> d1x i)) ==> tide b L n a D Rn Wn Good m0 d2x h
proof
  intro; unfold_at h1 [tide_def]; unfold [tide_def]; conjs
  { intro; have q "d2x i <=> d1x i" { apply h2; assumption }; have dd "d2x i" { assumption }; unfold_at dd [q]; have z "!i. i < n ==> d1x i ==> Good i h" { assumption }; apply z >> assumption }
  { intro; have q "d2x i <=> d1x i" { apply h2; assumption }; have dd "~d2x i" { assumption }; unfold_at dd [q]; have z "!i x. i < n ==> ~d1x i ==> Rn i x \/ Wn i x ==> h x = m0 x" { assumption }; apply z "i" >> assumption }
  { assumption } { assumption }
qed

define anchored b L a (e:num -> num) c h = (shelved h a e /\ (0 < L ==> load 8 h (b + 256) = c));

define finishes f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv c e (P:pool -> mach -> (num -> bool) -> (num -> bool) -> bool) =
  (world f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv ==> !B s z y h nf vf gave. (!j. 15 <= j ==> ~scratch j ==> ~(j = 31) ==> s j = e j) ==> s 31 = a + 64 ==> tide b L n a D Rn Wn Good m0 (\i. T) h ==> anchored b L a e c h ==>
    crewed b L (kids p kr kz kc kn kv) RP WP Rn Wn c 0 0 B blank gave ==> P B (Mach s z y (e 30) h nf vf) blank gave);

theorem able_bench: !f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv c lo hi B out gave. world f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv ==> crewed b L (kids p kr kz kc kn kv) RP WP Rn Wn c lo hi B out gave ==> hi <= n ==> !x. bench a D x ==> may_see B out x /\ may_set B out x
proof
  intro; have st "site b L n fr a D RP WP Rn Wn" { apply world_site "f" "act" "p" "d1" "d2" "ds" "df" "b" "L" "n" "fr" "a" "D" "RP" "WP" "Rn" "Wn" "S" "Good" "m0" "kr" "kz" "kc" "kn" "kv"; assumption }; unfold_at st [site_def]
  have y "!x. bench a D x ==> RP x /\ WP x /\ ~plot b L x" { assumption }; have r "RP x /\ WP x /\ ~plot b L x" { apply y; assumption }; cases r
  have hl "hi <= L" { have z "crewed b L (kids p kr kz kc kn kv) RP WP Rn Wn c lo hi B out gave" { assumption }; unfold_at z [crewed_def]; assumption }
  have no "!r. r < hi ==> ~Rn r x /\ ~Wn r x /\ ~slip b r x /\ ~nest b r x"
  { intro; have q "!i x. i < n ==> Rn i x \/ Wn i x ==> RP x /\ ~plot b L x /\ ~bench a D x" { assumption }
    conjs { intro; have q2 "RP x /\ ~plot b L x /\ ~bench a D x" { apply q "r" { arith } { left; assumption } }; cases q2; absurd } { intro; have q2 "RP x /\ ~plot b L x /\ ~bench a D x" { apply q "r" { arith } { right; assumption } }; cases q2; absurd }
    { intro; have z "slip b r x" { assumption }; unfold_at z [slip_def]; have pl "plot b L x" { unfold [plot_def]; split >> arith }; absurd }
    { intro; have z "nest b r x" { assumption }; unfold_at z [nest_def]; have pl "plot b L x" { unfold [plot_def]; split >> arith }; absurd } }
  split
  { apply crewed_see "b" "L" "(kids p kr kz kc kn kv)" "RP" "WP" "Rn" "Wn" "c" "lo" "hi" "B" "out" "gave" { assumption } { assumption } { intro; intro; have z "kid_writes b Wn r x" { assumption }; unfold_at z [kid_writes_def]; have n1 "~Rn r x /\ ~Wn r x /\ ~slip b r x /\ ~nest b r x" { apply no; assumption }; cases n1; have two "Wn r x \/ nest b r x" { assumption }; cases two >> absurd } }
  { apply crewed_set "b" "L" "(kids p kr kz kc kn kv)" "RP" "WP" "Rn" "Wn" "c" "lo" "hi" "B" "out" "gave" { assumption } { assumption } { intro; intro; have z "kid_reads b Rn Wn r x" { assumption }; unfold_at z [kid_reads_def]; have n1 "~Rn r x /\ ~Wn r x /\ ~slip b r x /\ ~nest b r x" { apply no; assumption }; cases n1; have two "Rn r x \/ Wn r x \/ slip b r x \/ nest b r x" { assumption }; cases two >> absurd } }
qed

theorem able_count: !f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv c lo hi B out gave. world f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv ==> crewed b L (kids p kr kz kc kn kv) RP WP Rn Wn c lo hi B out gave ==> hi <= n ==> 0 < L ==> !x. b + 256 <= x ==> x < b + 264 ==> may_see B out x /\ may_set B out x
proof
  intro; have st "site b L n fr a D RP WP Rn Wn" { apply world_site "f" "act" "p" "d1" "d2" "ds" "df" "b" "L" "n" "fr" "a" "D" "RP" "WP" "Rn" "Wn" "S" "Good" "m0" "kr" "kz" "kc" "kn" "kv"; assumption }; unfold_at st [site_def]
  have y "!x. 0 < L ==> b + 256 <= x ==> x < b + 264 ==> RP x /\ WP x" { assumption }; have r "RP x /\ WP x" { apply y >> assumption }; cases r
  have hl "hi <= L" { have z "crewed b L (kids p kr kz kc kn kv) RP WP Rn Wn c lo hi B out gave" { assumption }; unfold_at z [crewed_def]; assumption }
  have pl "plot b L x" { unfold [plot_def]; split >> arith }
  have no "!r. r < hi ==> ~Rn r x /\ ~Wn r x /\ ~slip b r x /\ ~nest b r x"
  { intro; have q "!i x. i < n ==> Rn i x \/ Wn i x ==> RP x /\ ~plot b L x /\ ~bench a D x" { assumption }
    conjs { intro; have q2 "RP x /\ ~plot b L x /\ ~bench a D x" { apply q "r" { arith } { left; assumption } }; cases q2; absurd } { intro; have q2 "RP x /\ ~plot b L x /\ ~bench a D x" { apply q "r" { arith } { right; assumption } }; cases q2; absurd }
    { intro; have z "slip b r x" { assumption }; unfold_at z [slip_def]; arith }
    { intro; have z "nest b r x" { assumption }; unfold_at z [nest_def]; arith } }
  split
  { apply crewed_see "b" "L" "(kids p kr kz kc kn kv)" "RP" "WP" "Rn" "Wn" "c" "lo" "hi" "B" "out" "gave" { assumption } { assumption } { intro; intro; have z "kid_writes b Wn r x" { assumption }; unfold_at z [kid_writes_def]; have n1 "~Rn r x /\ ~Wn r x /\ ~slip b r x /\ ~nest b r x" { apply no; assumption }; cases n1; have two "Wn r x \/ nest b r x" { assumption }; cases two >> absurd } }
  { apply crewed_set "b" "L" "(kids p kr kz kc kn kv)" "RP" "WP" "Rn" "Wn" "c" "lo" "hi" "B" "out" "gave" { assumption } { assumption } { intro; intro; have z "kid_reads b Rn Wn r x" { assumption }; unfold_at z [kid_reads_def]; have n1 "~Rn r x /\ ~Wn r x /\ ~slip b r x /\ ~nest b r x" { apply no; assumption }; cases n1; have two "Rn r x \/ Wn r x \/ slip b r x \/ nest b r x" { assumption }; cases two >> absurd } }
qed

theorem crewed_idle: !b L kid RP WP Rn Wn c g k B out gave. crewed b L kid RP WP Rn Wn c g g B out gave ==> crewed b L kid RP WP Rn Wn c k k B blank gave \/ L < k
proof
  intro; by_cases "L < k" { right; assumption }
  { left; have bl "out = blank" { apply crewed_done "b" "L" "kid" "RP" "WP" "Rn" "Wn" "c" "g" "B" "out" "gave"; assumption }; unfold_at h1 [crewed_def]; unfold [crewed_def]; exists "Rd"; exists "Wr"; conjs
    { assumption } { ext; rewrite [blank_def]; split { intro; absurd } { intro; arith } } { arith } { intro; arith } { assumption } { intro; arith } { assumption } { intro; have no "~blank j" { apply blank_is }; absurd } }
qed

theorem finishes_use: !f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv c e P B s z y h nf vf gave. finishes f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv c e P ==> world f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv ==> (!j. 15 <= j ==> ~scratch j ==> ~(j = 31) ==> s j = e j) ==> s 31 = a + 64 ==> tide b L n a D Rn Wn Good m0 (\i. T) h ==> anchored b L a e c h ==>
    crewed b L (kids p kr kz kc kn kv) RP WP Rn Wn c 0 0 B blank gave ==> P B (Mach s z y (e 30) h nf vf) blank gave
proof intro; unfold_at h1 [finishes_def]; apply h1 >> assumption qed

theorem phase_close: !f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv c e P B s z y h nf vf out gave g. world f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv ==> finishes f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv c e P ==> desk s b n fr a e ==> small e ==> anchored b L a e c h ==>
  crewed b L (kids p kr kz kc kn kv) RP WP Rn Wn c g g B out gave ==> g <= n ==> tide b L n a D Rn Wn Good m0 (\i. T) h ==> drives f act (polls f (resign act)) P B (Mach s z y (p + 208) h nf vf) out gave
proof
  intro; have w "world f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv" { assumption }; unfold_at w [world_def]; have st "site b L n fr a D RP WP Rn Wn" { assumption }; unfold_at st [site_def]
  have bl "out = blank" { apply crewed_done "b" "L" "(kids p kr kz kc kn kv)" "RP" "WP" "Rn" "Wn" "c" "g" "B" "out" "gave"; assumption }
  have id "crewed b L (kids p kr kz kc kn kv) RP WP Rn Wn c 0 0 B blank gave" { have two "crewed b L (kids p kr kz kc kn kv) RP WP Rn Wn c 0 0 B blank gave \/ L < 0" { apply crewed_idle "b" "L" "(kids p kr kz kc kn kv)" "RP" "WP" "Rn" "Wn" "c" "g" "0" "B" "out" "gave"; assumption }; cases two { assumption } { arith } }
  have rb "!x. bench a D x ==> may_see B out x /\ may_set B out x" { apply able_bench "f" "act" "p" "d1" "d2" "ds" "df" "b" "L" "n" "fr" "a" "D" "RP" "WP" "Rn" "Wn" "S" "Good" "m0" "kr" "kz" "kc" "kn" "kv" "c" "g" "g" "B" "out" "gave" >> assumption }
  have an "anchored b L a e c h" { assumption }; unfold_at an [anchored_def]
  apply drives_code; apply seg_close "p" "b" "n" "fr" "a" "e" { assumption } { assumption } { assumption } { assumption } { assumption }
  { unfold [able_def]; intro; have r "may_see B out (a + j) /\ may_set B out (a + j)" { apply rb; unfold [bench_def]; split >> arith }; cases r; assumption }
  { assumption } { assumption }
  intro; apply leave; apply drives_now; rewrite [bl]; apply finishes_use "f" "act" "p" "d1" "d2" "ds" "df" "b" "L" "n" "fr" "a" "D" "RP" "WP" "Rn" "Wn" "S" "Good" "m0" "kr" "kz" "kc" "kn" "kv" "c" >> assumption
qed

define fruit (Good:num -> (num -> num) -> bool) (m:num -> num) i t = (Good i (memory t) /\ !x. m x < 256 ==> memory t x < 256);

theorem child_ends: !f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv B c i m. world f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv ==> kid_place b L (kids p kr kz kc kn kv) Rn Wn c i B ==> i < L ==> i < n ==> 1 <= c ==> c < WORD ==> kid_memory b fr Rn Wn m0 i m ==>
  part_ends f act B (seat L i c) (resign act (seat L i c)) m /\ !e. part_run f act B (seat L i c) m e ==> Good i (memory e) /\ (!x. m x < 256 ==> memory e x < 256) /\ !x. ~kid_writes b Wn i x ==> memory e x = m x
proof
  intro; unfold_at h1 [world_def]; unfold_at h2 [kid_place_def]
  have s "bay L (seat L i c) = i /\ lap L (seat L i c) = c" { apply seat_places >> assumption }; cases s
  have ps "0 < seat L i c" { rewrite [seat_def]; arith }
  have ks "kid_state b L p kr act (seat L i c)" { have y "!j. 0 < j ==> kid_state b L p kr act j" { assumption }; apply y; assumption }
  have er "part_reads B (seat L i c) = kid_reads b Rn Wn i" { assumption }; have ew "part_writes B (seat L i c) = kid_writes b Wn i" { assumption }
  have ed "done_at B (seat L i c) = b + i * 131072 + 128" { assumption }; have en "number B (seat L i c) = c" { assumption }; have ee "part_entry B (seat L i c) = gain (kids p kr kz kc kn kv (seat L i c)) 8 c" { assumption }
  have dc "decent f act" { assumption }
  have la "act (p + 280) = Last 8 T 0 9" { assumption }
  have un "f (p + 280) = Undefined" { have dx "decent f act" { assumption }; unfold_at dx [decent_def]; have dd "act (p + 280) = Quiet \/ f (p + 280) = Undefined" { have y "!p. act p = Quiet \/ f p = Undefined" { assumption }; apply y }; cases dd { have x "act (p + 280) = Quiet" { assumption }; have k "quietly (act (p + 280))" { rewrite [x, quietly_def] }; unfold_at k [la, quietly_def]; absurd } { assumption } }
  have pl "placed_on (part_entry B (seat L i c)) m = Mach (UPDATE (kr (seat L i c)) 8 c) (kz (seat L i c)) (kc (seat L i c)) (p + 232) m (kn (seat L i c)) (kv (seat L i c))"
  { have q "WADD (p + 228) 4 = p + 232" { apply wadd_small >> arith }; have v "MOD c WORD = c" { apply fits_word; assumption }; rewrite [ee, kids_def]; simp [gain_def, placed_on_def, aput_def, alim_def, q, v] }
  have rt "returns f (part_reads B (seat L i c)) (part_writes B (seat L i c)) (placed_on (part_entry B (seat L i c)) m) (\t. tells_word act t (done_at B (seat L i c)) (number B (seat L i c)) /\ heads f nothing nothing (resign act (seat L i c)) (pass (shed t)) /\ fruit Good m i t)"
  { rewrite [er, ew, ed, en, pl, resign_def, fruit_def]; apply kid_part "f" "act" "p" "b" "L" "n" "fr" "a" "D" "RP" "WP" "Rn" "Wn" "S" "Good" "m0" >> assumption }
  have both "part_ends f act B (seat L i c) (resign act (seat L i c)) m /\ !e. part_run f act B (seat L i c) m e ==> fruit Good m i e"
  { apply part_from { assumption } { assumption } }
  cases both; split { assumption }
  { intro; have y "!e. part_run f act B (seat L i c) m e ==> fruit Good m i e" { assumption }
    have z "fruit Good m i e" { apply y; assumption }; unfold_at z [fruit_def]; conjs { assumption } { assumption }
    { have pr "part_run f act B (seat L i c) m e" { assumption }; unfold_at pr [part_run_def, er, ew]
      have o "!q. ~kid_writes b Wn i q ==> memory e q = memory (placed_on (part_entry B (seat L i c)) m) q" { apply reaches_outside "f" "kid_reads b Rn Wn i"; assumption }; unfold_at o [placed_memory]; assumption } }
qed

define posts b fr k g h = !r. k <= r ==> r < g ==> told b fr r h;

theorem told_same: !b fr r h g. told b fr r h ==> (!x. slip b r x ==> g x = h x) ==> told b fr r g
proof
  intro; unfold_at h1 [told_def]; unfold [told_def]
  have e1 "load 8 g (b + r * 131072 + 512) = load 8 h (b + r * 131072 + 512)" { apply load_agree; intro; apply h2; unfold [slip_def]; split >> arith }
  have e2 "load 8 g (b + r * 131072 + 520) = load 8 h (b + r * 131072 + 520)" { apply load_agree; intro; apply h2; unfold [slip_def]; split >> arith }
  rewrite [e1, e2]; split >> assumption
qed

theorem posts_same: !b fr k g h m. posts b fr k g h ==> (!r x. k <= r ==> r < g ==> slip b r x ==> m x = h x) ==> posts b fr k g m
proof
  intro; unfold_at h1 [posts_def]; unfold [posts_def]; intro; apply told_same "b" "fr" "r" "h" { apply h1 >> assumption } { intro; apply h2 "r" >> assumption }
qed

theorem anchored_same: !b L a e c h g. anchored b L a e c h ==> (!x. a <= x ==> x < a + 64 ==> g x = h x) ==> (!x. 0 < L ==> b + 256 <= x ==> x < b + 264 ==> g x = h x) ==> anchored b L a e c g
proof
  intro; unfold_at h1 [anchored_def]; have sh "shelved h a e" { assumption }; unfold_at sh [shelved_def]; unfold [anchored_def]; split
  { have k "!j. j + 8 <= 64 ==> load 8 g (a + j) = load 8 h (a + j)" { intro; apply load_agree; intro; apply h2 >> arith }
    have k0 "load 8 g a = load 8 h a" { apply load_agree; intro; apply h2 >> arith }
    have k1 "load 8 g (a + 8) = load 8 h (a + 8)" { apply k; arith }; have k2 "load 8 g (a + 16) = load 8 h (a + 16)" { apply k; arith }; have k3 "load 8 g (a + 24) = load 8 h (a + 24)" { apply k; arith }
    have k4 "load 8 g (a + 32) = load 8 h (a + 32)" { apply k; arith }; have k5 "load 8 g (a + 40) = load 8 h (a + 40)" { apply k; arith }; have k6 "load 8 g (a + 48) = load 8 h (a + 48)" { apply k; arith }; have k7 "load 8 g (a + 56) = load 8 h (a + 56)" { apply k; arith }
    unfold [shelved_def]; rewrite [k0, k1, k2, k3, k4, k5, k6, k7]; conjs >> assumption }
  { intro; have e1 "load 8 g (b + 256) = load 8 h (b + 256)" { apply load_agree; intro; apply h3 >> { assumption | arith } }; rewrite [e1]; have y "0 < L ==> load 8 h (b + 256) = c" { assumption }; apply y; assumption }
qed

theorem taken_state: !f act B j s z k q h nf vf e. part_run f act B j h e ==> number B j < WORD ==> WADD q 4 = q + 4 ==>
  taken_back B j (Mach s z k q h nf vf) e 8 = Mach (UPDATE s 8 (number B j)) z k (q + 4) (memory e) nf vf
proof
  intro; unfold_at h1 [part_run_def]
  have o "!x. ~part_writes B j x ==> memory e x = memory (placed_on (part_entry B j) h) x" { apply reaches_outside "f" "part_reads B j"; assumption }; unfold_at o [placed_memory]
  have eq "(\q. if part_writes B j q then memory e q else h q) = memory e" { ext; by_cases "part_writes B j x" { simp [h4] } { have oo "memory e x = h x" { have y "!x. ~part_writes B j x ==> memory e x = h x" { assumption }; apply y; assumption }; simp [h4, oo] } }
  have v "MOD (number B j) WORD = number B j" { apply fits_word; assumption }
  rewrite [taken_back_def]; simp [memory_def, eq, gain_def, placed_on_def, aput_def, alim_def, h3, v]
qed

theorem crewed_only: !b L kid RP WP Rn Wn c lo hi B out gave k. crewed b L kid RP WP Rn Wn c lo hi B out gave ==> lo <= k ==> k < hi ==>
  !i. child B i ==> out i ==> done_at B i = done_at B (seat L k c) ==> i = seat L k c
proof
  intro; have o "?r. lo <= r /\ r < hi /\ i = seat L r c" { have z "crewed b L kid RP WP Rn Wn c lo hi B out gave" { assumption }; unfold_at z [crewed_def]; have eo "out = (\j. ?r. lo <= r /\ r < hi /\ j = seat L r c)" { assumption }; have oi "out i" { assumption }; unfold_at oi [eo]; exists "r"; conjs >> assumption }
  cases o; have ei "i = seat L r c" { assumption }
  have a1 "kid_place b L kid Rn Wn c r B /\ out (seat L r c)" { apply crewed_place "b" "L" "kid" "RP" "WP" "Rn" "Wn" "c" "lo" "hi" "B" "out" "gave" >> assumption }
  have a2 "kid_place b L kid Rn Wn c k B /\ out (seat L k c)" { apply crewed_place "b" "L" "kid" "RP" "WP" "Rn" "Wn" "c" "lo" "hi" "B" "out" "gave" >> assumption }
  cases a1; cases a2; have b1 "kid_place b L kid Rn Wn c r B" { assumption }; have b2 "kid_place b L kid Rn Wn c k B" { assumption }; unfold_at b1 [kid_place_def]; unfold_at b2 [kid_place_def]
  have d1 "done_at B (seat L r c) = b + r * 131072 + 128" { assumption }; have d2 "done_at B (seat L k c) = b + k * 131072 + 128" { assumption }
  have eq "done_at B i = done_at B (seat L k c)" { assumption }; unfold_at eq [ei, d1, d2]; have rk "r = k" { arith }; rewrite [ei, rk]
qed

define mild a h g = ((!x. ~(a <= x + 8192 /\ x < a) ==> (g:num -> num) x = h x) /\ (!x. (h:num -> num) x < 256 ==> g x < 256));

theorem mild_keeps: !f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv done e c k g h m. world f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv ==> g <= L ==> mild a h m ==> tide b L n a D Rn Wn Good m0 done h ==> anchored b L a e c h ==> posts b fr k g h ==>
  tide b L n a D Rn Wn Good m0 done m /\ anchored b L a e c m /\ posts b fr k g m
proof
  intro; have st "site b L n fr a D RP WP Rn Wn" { apply world_site "f" "act" "p" "d1" "d2" "ds" "df" "b" "L" "n" "fr" "a" "D" "RP" "WP" "Rn" "Wn" "S" "Good" "m0" "kr" "kz" "kc" "kn" "kv"; assumption }; unfold_at st [site_def]
  have far "!x. ~bench a D x ==> m x = h x" { intro; have z "mild a h m" { assumption }; unfold_at z [mild_def]; have y "!x. ~(a <= x + 8192 /\ x < a) ==> m x = h x" { assumption }; apply y; intro; have be "bench a D x" { unfold [bench_def]; split >> arith }; absurd }
  have off "!x. plot b L x ==> m x = h x" { intro; apply far; intro; have y "!x. bench a D x ==> RP x /\ WP x /\ ~plot b L x" { assumption }; have r "RP x /\ WP x /\ ~plot b L x" { apply y; assumption }; cases r; absurd }
  conjs
  { apply tide_same "f" "act" "p" "d1" "d2" "ds" "df" "b" "L" "n" "fr" "a" "D" "RP" "WP" "Rn" "Wn" "S" "Good" "m0" "kr" "kz" "kc" "kn" "kv" "done" "h" { assumption } { assumption } { intro; apply far; assumption }
    { have z "mild a h m" { assumption }; unfold_at z [mild_def]; assumption } }
  { apply anchored_same "b" "L" "a" "e" "c" "h" { assumption }
    { intro; have z "mild a h m" { assumption }; unfold_at z [mild_def]; have y "!x. ~(a <= x + 8192 /\ x < a) ==> m x = h x" { assumption }; apply y; intro; arith }
    { intro; apply off; unfold [plot_def]; split >> arith } }
  { apply posts_same "b" "fr" "k" "g" "h" { assumption } { intro; apply off; have sl "slip b r x" { assumption }; unfold_at sl [slip_def]; unfold [plot_def]; split >> arith } }
qed

theorem call_through: !f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv P c lo hi B out gave s z y q h nf vf. world f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv ==> crewed b L (kids p kr kz kc kn kv) RP WP Rn Wn c lo hi B out gave ==> hi <= n ==> act q = Call steady T 8192 ==> s 31 = a ==>
  (!t m z y nf vf. (!j. 16 <= j ==> ~scratch j ==> t j = s j) ==> mild a h m ==> drives f act (polls f (resign act)) P B (Mach t z y (s 30) m nf vf) out gave) ==>
  drives f act (polls f (resign act)) P B (Mach s z y q h nf vf) out gave
proof
  intro; have rb "!x. bench a D x ==> may_see B out x /\ may_set B out x" { apply able_bench "f" "act" "p" "d1" "d2" "ds" "df" "b" "L" "n" "fr" "a" "D" "RP" "WP" "Rn" "Wn" "S" "Good" "m0" "kr" "kz" "kc" "kn" "kv" "c" "lo" "hi" "B" "out" "gave" >> assumption }
  have st "site b L n fr a D RP WP Rn Wn" { apply world_site "f" "act" "p" "d1" "d2" "ds" "df" "b" "L" "n" "fr" "a" "D" "RP" "WP" "Rn" "Wn" "S" "Good" "m0" "kr" "kz" "kc" "kn" "kv"; assumption }; unfold_at st [site_def]; have sp "s 31 = a" { assumption }
  apply drives_call "f" "act" "(polls f (resign act))" "P" "B" "Mach s z y q h nf vf" "out" "gave" "steady" "T" "8192" { rewrite [counter_def]; assumption }
  { intro; have bw "below 8192 (bank (Mach s z y q h nf vf) 31) q'" { assumption }; unfold_at bw [bank_def, below_def, sp]
    have r "may_see B out q' /\ may_set B out q'" { apply rb; unfold [bench_def]; split >> arith }; cases r; assumption }
  { intro; use mach_cases "v"; have cv "v = Mach x0 x1 x2 x3 x4 x5 x6" { assumption }
    have cl "called steady T 8192 (Mach s z y q h nf vf) v" { assumption }; unfold_at cl [cv, called_def, bank_def, counter_def, memory_def, below_def, sp]
    have ec0 "x3 = (if T then s 30 else WADD q 4)" { assumption }; have ec "x3 = s 30" { rewrite [ec0]; simp }; rewrite [cv, ec]; have y "!t m z y nf vf. (!j. 16 <= j ==> ~scratch j ==> t j = s j) ==> mild a h m ==> drives f act (polls f (resign act)) P B (Mach t z y (s 30) m nf vf) out gave" { assumption }
    apply y { intro; have k "!d. steady d ==> x0 d = s d" { assumption }; apply k; unfold [steady_def]; split >> assumption }
    { unfold [mild_def]; split { intro; have k "!q. ~(q < a /\ a <= q + 8192) ==> x4 q = h q" { assumption }; apply k; intro; have both "a <= x + 8192 /\ x < a" { split >> arith }; absurd }
      { intro; have k "!q. x4 q = h q \/ x4 q < 256" { assumption }; have two "x4 x = h x \/ x4 x < 256" { apply k }; cases two { have e "x4 x = h x" { assumption }; rewrite [e]; assumption } { assumption } } } }
qed

theorem desk_over: !r t b n fr a e. desk r b n fr a e ==> (!j. 16 <= j ==> ~scratch j ==> t j = r j) ==> desk t b n fr a e /\ t 20 = r 20 /\ t 23 = r 23 /\ t 30 = r 30
proof
  intro; unfold_at h1 [desk_def]
  have k19 "t 19 = r 19" { apply h2 { arith } { simp [scratch_def] } }; have k20 "t 20 = r 20" { apply h2 { arith } { simp [scratch_def] } }; have k21 "t 21 = r 21" { apply h2 { arith } { simp [scratch_def] } }
  have k22 "t 22 = r 22" { apply h2 { arith } { simp [scratch_def] } }; have k23 "t 23 = r 23" { apply h2 { arith } { simp [scratch_def] } }; have k30 "t 30 = r 30" { apply h2 { arith } { simp [scratch_def] } }; have k31 "t 31 = r 31" { apply h2 { arith } { simp [scratch_def] } }
  conjs { unfold [desk_def]; rewrite [k19, k21, k22, k31]; conjs { assumption } { assumption } { assumption } { assumption } { intro; have aw "away j" { assumption }; have q "t j = r j" { unfold_at aw [away_def]; apply h2 >> assumption }; rewrite [q]; have y "!j. away j ==> r j = e j" { assumption }; apply y; assumption } }
  { assumption } { assumption } { assumption }
qed

define polling b L p n fr a e k g c h (u:mach) = ?s z y nf vf. u = Mach s z y (p + 192) h nf vf /\ desk s b n fr a e /\ s 20 = k + 1 /\ s 23 = g /\ s 1 = c /\ s 9 = b + k * 131072 + 128 /\ k < L;

theorem desk_eight: !s b n fr a e v. desk s b n fr a e ==> desk (UPDATE s 8 v) b n fr a e
proof
  intro; unfold_at h1 [desk_def]; unfold [desk_def]; conjs { simp [put_apply]; assumption } { simp [put_apply]; assumption } { simp [put_apply]; assumption } { simp [put_apply]; assumption }
  { intro; have aw "away j" { assumption }; have ne "~(j = 8)" { intro; unfold_at aw [away_def]; arith }; have q "UPDATE s 8 v j = s j" { apply update_off; assumption }; rewrite [q]; have y "!j. away j ==> s j = e j" { assumption }; apply y; assumption }
qed

define taking f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv c e (P:pool -> mach -> (num -> bool) -> (num -> bool) -> bool) g d =
  !k s z y h nf vf B out gave. k + d = g ==> desk s b n fr a e ==> s 20 = k ==> s 23 = g ==> anchored b L a e c h ==> posts b fr k g h ==>
    crewed b L (kids p kr kz kc kn kv) RP WP Rn Wn c k g B out gave ==> g <= n ==> tide b L n a D Rn Wn Good m0 (\i. i < k \/ g <= i) h ==> drives f act (polls f (resign act)) P B (Mach s z y (p + 160) h nf vf) out gave;

theorem fetch_none: !f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv c e P g. world f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv ==> finishes f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv c e P ==> small e ==> taking f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv c e P g 0
proof
  intro; have w "world f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv" { assumption }; unfold_at w [world_def]
  have st "site b L n fr a D RP WP Rn Wn" { assumption }; unfold_at st [site_def]; have wo "world f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv" { assumption }
  unfold [taking_def]; intro
  have kg "k = g" { arith }; have cr "crewed b L (kids p kr kz kc kn kv) RP WP Rn Wn c k g B out gave" { assumption }; unfold_at cr [kg]
    have hl "g <= L" { have z "crewed b L (kids p kr kz kc kn kv) RP WP Rn Wn c g g B out gave" { assumption }; unfold_at z [crewed_def]; assumption }
    apply drives_code; apply seg_take "p" "d2" "b" "n" "fr" "a" "e" "L" "k" "g" "df" { assumption } { assumption } { assumption } { assumption } { assumption } { arith } { assumption } { assumption }
    { intro; apply leave; apply phase_close "f" "act" "p" "d1" "d2" "ds" "df" "b" "L" "n" "fr" "a" "D" "RP" "WP" "Rn" "Wn" "S" "Good" "m0" "kr" "kz" "kc" "kn" "kv" "c" "e" "P" "B" "s'" "z" "k'" "h" "nf" "vf" "out" "gave" "g" { assumption } { assumption } { assumption } { assumption } { assumption } { assumption } { assumption }
      { apply tide_eq "b" "L" "n" "a" "D" "Rn" "Wn" "Good" "m0" "\i. i < k \/ g <= i" { assumption } { intro; split { intro; arith } { intro; simp } } } }
    { intro; arith }
qed

theorem gain_is: !s z k q h nf vf w. w < WORD ==> WADD q 4 = q + 4 ==> gain (Mach s z k q h nf vf) 8 w = Mach (UPDATE s 8 w) z k (q + 4) h nf vf
proof intro; have v "MOD w WORD = w" { apply fits_word; assumption }; simp [gain_def, aput_def, alim_def, h2, v] qed

theorem seen_count: !f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv c lo hi B out gave e h. world f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv ==> crewed b L (kids p kr kz kc kn kv) RP WP Rn Wn c lo hi B out gave ==> hi <= n ==> 0 < L ==> anchored b L a e c h ==> able (may_see B out) (b + 256) 8 /\ load 8 h (b + 256) = c
proof
  intro; split
  { unfold [able_def]; intro; have g "!x. b + 256 <= x ==> x < b + 264 ==> may_see B out x /\ may_set B out x" { apply able_count "f" "act" "p" "d1" "d2" "ds" "df" "b" "L" "n" "fr" "a" "D" "RP" "WP" "Rn" "Wn" "S" "Good" "m0" "kr" "kz" "kc" "kn" "kv" "c" "lo" "hi" "B" "out" "gave" >> assumption }
    have r "may_see B out (b + 256 + j) /\ may_set B out (b + 256 + j)" { apply g >> arith }; cases r; assumption }
  { have an "anchored b L a e c h" { assumption }; unfold_at an [anchored_def]; have y "0 < L ==> load 8 h (b + 256) = c" { assumption }; apply y; assumption }
qed

theorem kid_ready: !f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv done c h i. world f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv ==> i < L ==> i < n ==> told b fr i h ==> tide b L n a D Rn Wn Good m0 done h ==> ~done i ==> kid_memory b fr Rn Wn m0 i h
proof
  intro; have st "site b L n fr a D RP WP Rn Wn" { apply world_site "f" "act" "p" "d1" "d2" "ds" "df" "b" "L" "n" "fr" "a" "D" "RP" "WP" "Rn" "Wn" "S" "Good" "m0" "kr" "kz" "kc" "kn" "kv"; assumption }; unfold_at st [site_def]; have tl "told b fr i h" { assumption }; unfold_at tl [told_def]; have ti "tide b L n a D Rn Wn Good m0 done h" { assumption }; unfold_at ti [tide_def]
  unfold [kid_memory_def]; conjs { assumption } { assumption }
  { intro; have w "world f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv" { assumption }; unfold_at w [world_def]; have y "!x. plot b L x \/ bench a D x ==> m0 x < 256" { assumption }; have y2 "!x. m0 x < 256 ==> h x < 256" { assumption }; apply y2; apply y; left; have ne "nest b i x" { assumption }; unfold_at ne [nest_def]; unfold [plot_def]; split >> arith }
  { intro; have y "!i x. i < n ==> ~done i ==> Rn i x \/ Wn i x ==> h x = m0 x" { assumption }; apply y "i" >> assumption }
qed

theorem polling_miss: !b L p n fr a e k g c h s z y nf vf v w. desk s b n fr a e ==> s 20 = k + 1 ==> s 23 = g ==> s 1 = c ==> s 9 = b + k * 131072 + 128 ==> k < L ==>
  polling b L p n fr a e k g c h (Mach (UPDATE (UPDATE s 8 v) 8 w) z y (p + 192) h nf vf)
proof
  intro; unfold [polling_def]; exists "UPDATE (UPDATE s 8 v) 8 w"; exists "z"; exists "y"; exists "nf"; exists "vf"; conjs { simp } { apply desk_eight; apply desk_eight; assumption }
  { simp [put_apply]; assumption } { simp [put_apply]; assumption } { simp [put_apply]; assumption } { simp [put_apply]; assumption } { assumption }
qed

theorem step_done: !i k g. (i < k + 1 \/ g <= i <=> (i < k \/ g <= i) \/ i = k)
proof
  intro; split { intro; cases h1 { by_cases "i = k" { right; assumption } { left; left; arith } } { left; right; assumption } }
  { intro; cases h1 { left; arith } { right; assumption } { left; arith } }
qed

theorem fetch_wait: !f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv c e P g d k B out gave h u. world f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv ==> small e ==> taking f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv c e P g d ==> k + (d + 1) = g ==> anchored b L a e c h ==> posts b fr k g h ==>
  crewed b L (kids p kr kz kc kn kv) RP WP Rn Wn c k g B out gave ==> g <= n ==> tide b L n a D Rn Wn Good m0 (\i. i < k \/ g <= i) h ==> polling b L p n fr a e k g c h u ==> drives f act (polls f (resign act)) P B u out gave
proof
  intro; have w "world f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv" { assumption }; unfold_at w [world_def]
  have st "site b L n fr a D RP WP Rn Wn" { assumption }; unfold_at st [site_def]; have wo "world f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv" { assumption }
  have kg "k < g" { arith }
  have cr "crewed b L (kids p kr kz kc kn kv) RP WP Rn Wn c k g B out gave" { assumption }; unfold_at cr [crewed_def]; have hl "g <= L" { assumption }; have cw "c < WORD" { assumption }
  have c1 "1 <= c" { have y "k < g ==> 1 <= c" { assumption }; apply y; assumption }
  have ck "crewed b L (kids p kr kz kc kn kv) RP WP Rn Wn c k g B out gave" { assumption }
  have pp "kid_place b L (kids p kr kz kc kn kv) Rn Wn c k B /\ out (seat L k c)" { apply crewed_place "b" "L" "(kids p kr kz kc kn kv)" "RP" "WP" "Rn" "Wn" "c" "k" "g" "B" "out" "gave" { assumption } { arith } { assumption } }; cases pp
  have kp "kid_place b L (kids p kr kz kc kn kv) Rn Wn c k B" { assumption }; unfold_at kp [kid_place_def]; have kp2 "kid_place b L (kids p kr kz kc kn kv) Rn Wn c k B" { assumption }
  have dn "done_at B (seat L k c) = b + k * 131072 + 128" { assumption }; have nb "number B (seat L k c) = c" { assumption }; have pw "part_writes B (seat L k c) = kid_writes b Wn k" { assumption }
  have w4 "WADD (p + 192) 4 = p + 196" { apply wadd_small >> arith }
  have km "kid_memory b fr Rn Wn m0 k h" { apply kid_ready "f" "act" "p" "d1" "d2" "ds" "df" "b" "L" "n" "fr" "a" "D" "RP" "WP" "Rn" "Wn" "S" "Good" "m0" "kr" "kz" "kc" "kn" "kv" "\i. i < k \/ g <= i" "c" { assumption } { arith } { arith } { have y "posts b fr k g h" { assumption }; unfold_at y [posts_def]; have y2 "!r. k <= r ==> r < g ==> told b fr r h" { assumption }; apply y2 >> arith } { assumption } { intro; have two "k < k \/ g <= k" { assumption }; cases two >> arith } }
  apply drives_wait "f" "act" "(polls f (resign act))" "P" "B" "polling b L p n fr a e k g c h" "u" "out" "gave" "seat L k c" { assumption } { assumption }
  { apply crewed_only "b" "L" "(kids p kr kz kc kn kv)" "RP" "WP" "Rn" "Wn" "c" "k" "g" "B" "out" "gave" { assumption } { arith } { assumption } }
  { intro; have po "polling b L p n fr a e k g c h u'" { assumption }; unfold_at po [polling_def]; have eu "u' = Mach s z y (p + 192) h nf vf" { assumption }
    have s9 "s 9 = b + k * 131072 + 128" { assumption }; have s1 "s 1 = c" { assumption }; have s20 "s 20 = k + 1" { assumption }; have s23 "s 23 = g" { assumption }; have ds "desk s b n fr a e" { assumption }
    exists "8"; exists "9"; conjs
    { unfold [asks_word_def]; exists "1"; rewrite [eu, counter_def]; split { assumption } { simp } }
    { rewrite [eu, bank_def, dn]; assumption }
    { intro; have ne "~(w = c)" { have y "~(w = number B (seat L k c))" { assumption }; unfold_at y [nb]; assumption }
      have gi "gain (Mach s z y (p + 192) h nf vf) 8 w = Mach (UPDATE s 8 w) z y (p + 192 + 4) h nf vf" { apply gain_is { assumption } { rewrite [w4]; arith } }
      rewrite [eu, gi]; have p6 "p + 192 + 4 = p + 196" { arith }; rewrite [p6]
      apply seg_miss "p" "d2" "w" "c" { assumption } { assumption } { simp [put_apply] } { simp [put_apply]; assumption } { assumption } { assumption } { assumption }
      apply leave; apply polling_miss >> assumption }
    { intro; have pr "part_run f act B (seat L k c) (memory u') e'" { assumption }; unfold_at pr [eu, memory_def]
      have ce "part_ends f act B (seat L k c) (resign act (seat L k c)) h /\ !e. part_run f act B (seat L k c) h e ==> Good k (memory e) /\ (!x. h x < 256 ==> memory e x < 256) /\ !x. ~kid_writes b Wn k x ==> memory e x = h x" { apply child_ends "f" "act" "p" "d1" "d2" "ds" "df" "b" "L" "n" "fr" "a" "D" "RP" "WP" "Rn" "Wn" "S" "Good" "m0" "kr" "kz" "kc" "kn" "kv" >> { assumption | arith } }
      cases ce; have cf "Good k (memory e') /\ (!x. h x < 256 ==> memory e' x < 256) /\ !x. ~kid_writes b Wn k x ==> memory e' x = h x" { have y "!e. part_run f act B (seat L k c) h e ==> Good k (memory e) /\ (!x. h x < 256 ==> memory e x < 256) /\ !x. ~kid_writes b Wn k x ==> memory e x = h x" { assumption }; apply y; assumption }
      cases cf; have oo "!x. ~kid_writes b Wn k x ==> memory e' x = h x" { assumption }; have by "!x. h x < 256 ==> memory e' x < 256" { assumption }
      have ts "taken_back B (seat L k c) (Mach s z y (p + 192) h nf vf) e' 8 = Mach (UPDATE s 8 (number B (seat L k c))) z y (p + 192 + 4) (memory e') nf vf" { apply taken_state "f" "act" { assumption } { rewrite [nb]; assumption } { rewrite [w4]; arith } }
      rewrite [eu, ts, nb]; have p6 "p + 192 + 4 = p + 196" { arith }; rewrite [p6]
      have apart "!i x. i < n ==> Rn i x \/ Wn i x ==> ~plot b L x /\ ~bench a D x" { intro; have y "!i x. i < n ==> Rn i x \/ Wn i x ==> RP x /\ ~plot b L x /\ ~bench a D x" { assumption }; have r "RP x /\ ~plot b L x /\ ~bench a D x" { apply y "i" >> assumption }; cases r; split >> assumption }
      have inside "!x. nest b k x ==> plot b L x" { intro; have ns "nest b k x" { assumption }; unfold_at ns [nest_def]; unfold [plot_def]; split >> arith }
      have same "!x. ~Wn k x ==> ~nest b k x ==> memory e' x = h x" { intro; apply oo; intro; have kw "kid_writes b Wn k x" { assumption }; unfold_at kw [kid_writes_def]; have two "Wn k x \/ nest b k x" { assumption }; cases two >> absurd }
      have onplot "!x. plot b L x ==> ~nest b k x ==> memory e' x = h x" { intro; apply same { intro; have r "~plot b L x /\ ~bench a D x" { apply apart "k" { arith } { right; assumption } }; cases r; absurd } { assumption } }
      apply drives_code; apply seg_hit "p" "d2" "b" "n" "fr" "a" "e" "c" { assumption } { assumption } { apply desk_eight; assumption } { simp [put_apply] } { simp [put_apply]; assumption } { assumption }
      intro; apply leave
      have t20 "t 20 = k + 1" { have y "t 20 = UPDATE s 8 c 20" { assumption }; rewrite [y]; simp [put_apply]; assumption }; have t23 "t 23 = g" { have y "t 23 = UPDATE s 8 c 23" { assumption }; rewrite [y]; simp [put_apply]; assumption }
      have ta "taking f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv c e P g d" { assumption }; unfold_at ta [taking_def]
      have go "!k s z y h nf vf B out gave. k + d = g ==> desk s b n fr a e ==> s 20 = k ==> s 23 = g ==> anchored b L a e c h ==> posts b fr k g h ==> crewed b L (kids p kr kz kc kn kv) RP WP Rn Wn c k g B out gave ==> g <= n ==> tide b L n a D Rn Wn Good m0 (\i. i < k \/ g <= i) h ==> drives f act (polls f (resign act)) P B (Mach s z y (p + 160) h nf vf) out gave" { assumption }
      apply go "k + 1" { arith } { assumption } { assumption } { assumption }
      { apply anchored_same "b" "L" "a" "e" "c" "h" { assumption }
        { intro; apply same { intro; have r "~plot b L x /\ ~bench a D x" { apply apart "k" { arith } { right; assumption } }; cases r; have be "bench a D x" { unfold [bench_def]; split >> arith }; absurd }
          { intro; have pl "plot b L x" { apply inside; assumption }; have be "bench a D x" { unfold [bench_def]; split >> arith }; have y "!x. bench a D x ==> RP x /\ WP x /\ ~plot b L x" { assumption }; have r "RP x /\ WP x /\ ~plot b L x" { apply y; assumption }; cases r; absurd } }
        { intro; apply onplot { unfold [plot_def]; split >> arith } { intro; have ns "nest b k x" { assumption }; unfold_at ns [nest_def]; arith } } }
      { apply posts_same "b" "fr" "k + 1" "g" "h" { have y "posts b fr k g h" { assumption }; unfold_at y [posts_def]; have y2 "!r. k <= r ==> r < g ==> told b fr r h" { assumption }; unfold [posts_def]; intro; apply y2 >> arith }
        { intro; have sl "slip b r x" { assumption }; unfold_at sl [slip_def]; apply onplot { unfold [plot_def]; split >> arith } { intro; have ns "nest b k x" { assumption }; unfold_at ns [nest_def]; arith } } }
      { apply crewed_back { assumption } { assumption } }
      { assumption }
      { apply tide_part "f" "act" "p" "d1" "d2" "ds" "df" "b" "L" "n" "fr" "a" "D" "RP" "WP" "Rn" "Wn" "S" "Good" "m0" "kr" "kz" "kc" "kn" "kv" "\i. i < k \/ g <= i" "\i. i < k + 1 \/ g <= i" "h" "memory e'" "k" { assumption } { assumption } { arith } { intro; have two "k < k \/ g <= k" { assumption }; cases two >> arith } { assumption }
        { intro; apply same { assumption } { intro; have pl "plot b L x" { apply inside; assumption }; absurd } }
        { assumption }
        { intro; apply step_done } } } }
  { assumption }
qed

theorem fetch_more: !f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv c e P g d. world f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv ==> small e ==> taking f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv c e P g d ==> taking f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv c e P g (d + 1)
proof
  intro; have w "world f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv" { assumption }; unfold_at w [world_def]
  have st "site b L n fr a D RP WP Rn Wn" { assumption }; unfold_at st [site_def]; have wo "world f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv" { assumption }
  unfold [taking_def]; intro; have kg "k < g" { arith }
  have hl "g <= L" { have z "crewed b L (kids p kr kz kc kn kv) RP WP Rn Wn c k g B out gave" { assumption }; unfold_at z [crewed_def]; assumption }
  have cw "c < WORD" { have z "crewed b L (kids p kr kz kc kn kv) RP WP Rn Wn c k g B out gave" { assumption }; unfold_at z [crewed_def]; assumption }
  apply drives_code; apply seg_take "p" "d2" "b" "n" "fr" "a" "e" "L" "k" "g" "df" { assumption } { assumption } { assumption } { assumption } { assumption } { arith } { assumption } { assumption }
  { intro; arith }
  { intro; apply leave; have ds "desk s' b n fr a e" { assumption }; note dq desk_is "s'" "b" "n" "fr" "a" "e"; have dv "s' 19 = b /\ s' 21 = n /\ s' 22 = fr /\ s' 31 = a" { apply dq; assumption }; cases dv
    have s30 "s' 30 = p + 176" { assumption }; have s20 "s' 20 = k" { assumption }; have s23 "s' 23 = g" { assumption }
    apply call_through "f" "act" "p" "d1" "d2" "ds" "df" "b" "L" "n" "fr" "a" "D" "RP" "WP" "Rn" "Wn" "S" "Good" "m0" "kr" "kz" "kc" "kn" "kv" "P" "c" "k" "g" "B" "out" "gave" "s'" { assumption } { assumption } { assumption } { assumption } { assumption }
    intro; rewrite [s30]
    have ov "desk t b n fr a e /\ t 20 = s' 20 /\ t 23 = s' 23 /\ t 30 = s' 30" { apply desk_over >> assumption }; cases ov
    have t20 "t 20 = k" { have y "t 20 = s' 20" { assumption }; rewrite [y]; assumption }; have t23 "t 23 = g" { have y "t 23 = s' 23" { assumption }; rewrite [y]; assumption }
    have mk "tide b L n a D Rn Wn Good m0 (\i. i < k \/ g <= i) m /\ anchored b L a e c m /\ posts b fr k g m" { apply mild_keeps "f" "act" "p" "d1" "d2" "ds" "df" "b" "L" "n" "fr" "a" "D" "RP" "WP" "Rn" "Wn" "S" "Good" "m0" "kr" "kz" "kc" "kn" "kv" "\i. i < k \/ g <= i" "e" "c" "k" "g" "h" >> assumption }; cases mk
    have sc "able (may_see B out) (b + 256) 8 /\ load 8 m (b + 256) = c" { apply seen_count "f" "act" "p" "d1" "d2" "ds" "df" "b" "L" "n" "fr" "a" "D" "RP" "WP" "Rn" "Wn" "S" "Good" "m0" "kr" "kz" "kc" "kn" "kv" "c" "k" "g" "B" "out" "gave" "e" { assumption } { assumption } { assumption } { arith } { assumption } }; cases sc
    apply drives_code; apply seg_finished "p" "d2" "b" "n" "fr" "a" "e" "L" "k" "g" "c" { assumption } { assumption } { assumption } { assumption } { assumption } { arith } { assumption } { assumption } { assumption } { assumption } { assumption }
    intro; apply leave; apply fetch_wait "f" "act" "p" "d1" "d2" "ds" "df" "b" "L" "n" "fr" "a" "D" "RP" "WP" "Rn" "Wn" "S" "Good" "m0" "kr" "kz" "kc" "kn" "kv" "c" "e" "P" "g" "d" "k" "B" "out" "gave" "m" { assumption } { assumption } { assumption } { assumption } { assumption } { assumption } { assumption } { assumption } { assumption }
    unfold [polling_def]; exists "s''"; exists "z"; exists "y"; exists "nf"; exists "vf"; conjs { simp } { assumption } { assumption } { assumption } { assumption } { assumption } { arith } }
qed

theorem fetch_all: !f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv c e P g d. world f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv ==> finishes f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv c e P ==> small e ==> taking f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv c e P g d
proof
  intro; gen "d"; apply num_induct { apply fetch_none >> assumption } { intro; have q "SUC n' = n' + 1" { arith }; rewrite [q]; apply fetch_more >> assumption }
qed

define owning f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv c e (P:pool -> mach -> (num -> bool) -> (num -> bool) -> bool) g d =
  !j s z y h nf vf B out gave. j + d = n ==> g <= j ==> desk s b n fr a e ==> s 20 = j ==> s 23 = g ==> anchored b L a e c h ==> posts b fr 0 g h ==>
    crewed b L (kids p kr kz kc kn kv) RP WP Rn Wn c 0 g B out gave ==> tide b L n a D Rn Wn Good m0 (\i. g <= i /\ i < j) h ==> drives f act (polls f (resign act)) P B (Mach s z y (p + 128) h nf vf) out gave;

theorem none_done: !i k g. (i < 0 \/ g <= i <=> g <= i) proof intro; split { intro; cases h1 { arith } { assumption } } { intro; right; assumption } qed

theorem own_none: !f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv c e P g. world f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv ==> finishes f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv c e P ==> small e ==> owning f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv c e P g 0
proof
  intro; have w "world f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv" { assumption }; unfold_at w [world_def]
  have st "site b L n fr a D RP WP Rn Wn" { assumption }; unfold_at st [site_def]; have wo "world f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv" { assumption }
  unfold [owning_def]; intro
  apply drives_code; apply seg_own "p" "d2" "b" "n" "fr" "a" "e" "j" "g" { assumption } { assumption } { assumption } { assumption } { assumption } { assumption }
  { intro; apply leave; have ta "taking f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv c e P g g" { apply fetch_all >> assumption }; unfold_at ta [taking_def]
    have go "!k s z y h nf vf B out gave. k + g = g ==> desk s b n fr a e ==> s 20 = k ==> s 23 = g ==> anchored b L a e c h ==> posts b fr k g h ==> crewed b L (kids p kr kz kc kn kv) RP WP Rn Wn c k g B out gave ==> g <= n ==> tide b L n a D Rn Wn Good m0 (\i. i < k \/ g <= i) h ==> drives f act (polls f (resign act)) P B (Mach s z y (p + 160) h nf vf) out gave" { assumption }
    apply go "0" { arith } { assumption } { assumption } { assumption } { assumption } { assumption } { assumption } { arith }
    { apply tide_eq "b" "L" "n" "a" "D" "Rn" "Wn" "Good" "m0" "\i. g <= i /\ i < j" { assumption } { intro; split { intro; have two "i < 0 \/ g <= i" { assumption }; cases two { arith } { split >> arith } } { intro; right; assumption } } } }
  { intro; arith }
qed

theorem own_rights: !f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv c g j B out gave. world f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv ==> crewed b L (kids p kr kz kc kn kv) RP WP Rn Wn c 0 g B out gave ==> g <= j ==> j < n ==> (!x. Rn j x ==> may_see B out x) /\ (!x. Wn j x ==> may_see B out x /\ may_set B out x)
proof
  intro; have st "site b L n fr a D RP WP Rn Wn" { apply world_site "f" "act" "p" "d1" "d2" "ds" "df" "b" "L" "n" "fr" "a" "D" "RP" "WP" "Rn" "Wn" "S" "Good" "m0" "kr" "kz" "kc" "kn" "kv"; assumption }; unfold_at st [site_def]
  have in1 "!x. Rn j x \/ Wn j x ==> RP x /\ ~plot b L x /\ ~bench a D x" { intro; have y "!i x. i < n ==> Rn i x \/ Wn i x ==> RP x /\ ~plot b L x /\ ~bench a D x" { assumption }; apply y "j" >> assumption }
  have hl "g <= L" { have z "crewed b L (kids p kr kz kc kn kv) RP WP Rn Wn c 0 g B out gave" { assumption }; unfold_at z [crewed_def]; assumption }
  have lone "!i k x. i < n ==> k < n ==> ~(i = k) ==> Wn i x ==> ~Rn k x /\ ~Wn k x" { assumption }
  have out1 "!r x. r < g ==> Rn j x \/ Wn j x ==> ~slip b r x /\ ~nest b r x" { intro; have i1 "RP x /\ ~plot b L x /\ ~bench a D x" { apply in1; assumption }; cases i1; split
    { intro; have sl "slip b r x" { assumption }; unfold_at sl [slip_def]; have pl "plot b L x" { unfold [plot_def]; split >> arith }; absurd }
    { intro; have sl "nest b r x" { assumption }; unfold_at sl [nest_def]; have pl "plot b L x" { unfold [plot_def]; split >> arith }; absurd } }
  have see "!x. Rn j x \/ Wn j x ==> may_see B out x"
  { intro; have i1 "RP x /\ ~plot b L x /\ ~bench a D x" { apply in1; assumption }; cases i1
    apply crewed_see "b" "L" "(kids p kr kz kc kn kv)" "RP" "WP" "Rn" "Wn" "c" "0" "g" "B" "out" "gave" { assumption } { assumption }
    { intro; intro; have kw "kid_writes b Wn r x" { assumption }; unfold_at kw [kid_writes_def]; have two "Wn r x \/ nest b r x" { assumption }
      have o1 "~slip b r x /\ ~nest b r x" { apply out1 >> assumption }; cases o1; cases two
      { have l1 "~Rn j x /\ ~Wn j x" { apply lone "r" "j" { arith } { assumption } { intro; arith } { assumption } }; cases l1; have rw "Rn j x \/ Wn j x" { assumption }; cases rw >> absurd } { absurd } } }
  split { intro; apply see; left; assumption }
  { intro; split { apply see; right; assumption }
    { apply crewed_set "b" "L" "(kids p kr kz kc kn kv)" "RP" "WP" "Rn" "Wn" "c" "0" "g" "B" "out" "gave" { assumption } { have y "!i x. i < n ==> Wn i x ==> WP x" { assumption }; apply y "j" >> assumption }
      { intro; intro; have kw "kid_reads b Rn Wn r x" { assumption }; unfold_at kw [kid_reads_def]; have two "Rn r x \/ Wn r x \/ slip b r x \/ nest b r x" { assumption }
        have o1 "~slip b r x /\ ~nest b r x" { apply out1 { assumption } { right; assumption } }; cases o1
        have l1 "~Rn r x /\ ~Wn r x" { apply lone "j" "r" { assumption } { arith } { intro; arith } { assumption } }; cases l1; cases two >> absurd } } }
qed

theorem own_step: !f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv c e P g d. world f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv ==> small e ==> owning f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv c e P g d ==> owning f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv c e P g (d + 1)
proof
  intro; have w "world f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv" { assumption }; unfold_at w [world_def]
  have st "site b L n fr a D RP WP Rn Wn" { assumption }; unfold_at st [site_def]; have wo "world f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv" { assumption }
  unfold [owning_def]; intro; have jn "j < n" { arith }
  have ti "tide b L n a D Rn Wn Good m0 (\i. g <= i /\ i < j) h" { assumption }; unfold_at ti [tide_def]; have tid "tide b L n a D Rn Wn Good m0 (\i. g <= i /\ i < j) h" { assumption }
  have cr "crewed b L (kids p kr kz kc kn kv) RP WP Rn Wn c 0 g B out gave" { assumption }
  have rr "(!x. Rn j x ==> may_see B out x) /\ (!x. Wn j x ==> may_see B out x /\ may_set B out x)" { apply own_rights "f" "act" "p" "d1" "d2" "ds" "df" "b" "L" "n" "fr" "a" "D" "RP" "WP" "Rn" "Wn" "S" "Good" "m0" "kr" "kz" "kc" "kn" "kv" "c" "g" "j" "B" "out" "gave" >> assumption }; cases rr
  have rb "!x. bench a D x ==> may_see B out x /\ may_set B out x" { apply able_bench "f" "act" "p" "d1" "d2" "ds" "df" "b" "L" "n" "fr" "a" "D" "RP" "WP" "Rn" "Wn" "S" "Good" "m0" "kr" "kz" "kc" "kn" "kv" "c" "0" "g" "B" "out" "gave" { assumption } { assumption } { arith } }
  have in1 "!i x. i < n ==> Rn i x \/ Wn i x ==> RP x /\ ~plot b L x /\ ~bench a D x" { assumption }
  have tb "!x. bench a D x ==> RP x /\ WP x /\ ~plot b L x" { assumption }
  apply drives_code; apply seg_own "p" "d2" "b" "n" "fr" "a" "e" "j" "g" { assumption } { assumption } { assumption } { assumption } { assumption } { assumption }
  { intro; arith }
  { intro; have ds "desk s' b n fr a e" { assumption }; note dq desk_is "s'" "b" "n" "fr" "a" "e"; have dv "s' 19 = b /\ s' 21 = n /\ s' 22 = fr /\ s' 31 = a" { apply dq; assumption }; cases dv
    have s31 "s' 31 = a" { assumption }; have s30 "s' 30 = p + 148" { assumption }; have s20 "s' 20 = j" { assumption }; have s23 "s' 23 = g" { assumption }
    apply returns_then "\t. after_run s' h Good j t /\ !x. ~run_writes (s' 31) S Wn j x ==> memory t x = h x"
    { apply run_tight "f" "p + 288" "n" "fr" "S" "Rn" "Wn" "Good" "m0" { assumption } { assumption } { assumption } { assumption } { rewrite [s31]; assumption } { rewrite [s31]; arith } { rewrite [s31]; arith } { rewrite [s30]; arith } { assumption } { assumption }
      { rewrite [s31]; intro; have be "bench a D x" { unfold [bench_def]; split >> arith }; have r1 "may_see B out x /\ may_set B out x" { apply rb; assumption }; have r2 "RP x /\ WP x /\ ~plot b L x" { apply tb; assumption }; cases r1; cases r2
        conjs { assumption } { assumption } { have y "!x. plot b L x \/ bench a D x ==> m0 x < 256" { assumption }; have y2 "!x. m0 x < 256 ==> h x < 256" { assumption }; apply y2; apply y; right; assumption }
        { intro; split { intro; have i1 "RP x /\ ~plot b L x /\ ~bench a D x" { apply in1 "k" { assumption } { left; assumption } }; cases i1; absurd } { intro; have i1 "RP x /\ ~plot b L x /\ ~bench a D x" { apply in1 "k" { assumption } { right; assumption } }; cases i1; absurd } } }
      { intro; have y "!i x. i < n ==> ~(g <= i /\ i < j) ==> Rn i x \/ Wn i x ==> h x = m0 x" { assumption }; apply y "j" { assumption } { intro; arith } { assumption } } }
    intro; have ar "after_run s' h Good j t" { assumption }; unfold_at ar [after_run_def]
    have et "t = Mach s'' y d' (s' 30) g' na ov" { assumption }
    have ch "!x. ~run_writes (s' 31) S Wn j x ==> memory t x = h x" { assumption }; unfold_at ch [et, memory_def, s31]
    have ch2 "!x. ~run_writes a S Wn j x ==> g' x = h x" { assumption }
    have kr2 "!j. 16 <= j ==> ~scratch j ==> s'' j = s' j" { assumption }
    have ov2 "desk s'' b n fr a e /\ s'' 20 = s' 20 /\ s'' 23 = s' 23 /\ s'' 30 = s' 30" { apply desk_over >> assumption }; cases ov2
    have t20 "s'' 20 = j" { have y "s'' 20 = s' 20" { assumption }; rewrite [y]; assumption }; have t23 "s'' 23 = g" { have y "s'' 23 = s' 23" { assumption }; rewrite [y]; assumption }
    have same "!x. ~Wn j x ==> ~(a <= x + S /\ x < a) ==> g' x = h x" { intro; apply ch2; intro; have rw "run_writes a S Wn j x" { assumption }; unfold_at rw [run_writes_def]; have two "Wn j x \/ a <= x + S /\ x < a" { assumption }; cases two { absurd } { have both "a <= x + S /\ x < a" { split >> assumption }; absurd } }
    have onplot "!x. plot b L x ==> g' x = h x" { intro; apply same { intro; have i1 "RP x /\ ~plot b L x /\ ~bench a D x" { apply in1 "j" { assumption } { right; assumption } }; cases i1; absurd } { intro; have be "bench a D x" { unfold [bench_def]; split >> arith }; have r2 "RP x /\ WP x /\ ~plot b L x" { apply tb; assumption }; cases r2; absurd } }
    rewrite [et, s30]
    apply seg_ran "p" "b" "n" "fr" "a" "e" "j" "g" { assumption } { assumption } { assumption } { assumption } { assumption } { arith }
    intro; apply leave
    have ow "owning f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv c e P g d" { assumption }; unfold_at ow [owning_def]
    have go "!j s z y h nf vf B out gave. j + d = n ==> g <= j ==> desk s b n fr a e ==> s 20 = j ==> s 23 = g ==> anchored b L a e c h ==> posts b fr 0 g h ==> crewed b L (kids p kr kz kc kn kv) RP WP Rn Wn c 0 g B out gave ==> tide b L n a D Rn Wn Good m0 (\i. g <= i /\ i < j) h ==> drives f act (polls f (resign act)) P B (Mach s z y (p + 128) h nf vf) out gave" { assumption }
    apply go "j + 1" { arith } { arith } { assumption } { assumption } { assumption }
    { apply anchored_same "b" "L" "a" "e" "c" "h" { assumption }
      { intro; apply same { intro; have i1 "RP x /\ ~plot b L x /\ ~bench a D x" { apply in1 "j" { assumption } { right; assumption } }; cases i1; have be "bench a D x" { unfold [bench_def]; split >> arith }; absurd } { intro; arith } }
      { intro; apply onplot; unfold [plot_def]; split >> arith } }
    { have hl "g <= L" { unfold_at cr [crewed_def]; assumption }; apply posts_same "b" "fr" "0" "g" "h" { assumption } { intro; apply onplot; have sl "slip b r x" { assumption }; unfold_at sl [slip_def]; unfold [plot_def]; split >> arith } }
    { assumption }
    { apply tide_part "f" "act" "p" "d1" "d2" "ds" "df" "b" "L" "n" "fr" "a" "D" "RP" "WP" "Rn" "Wn" "S" "Good" "m0" "kr" "kz" "kc" "kn" "kv" "\i. g <= i /\ i < j" "\i. g <= i /\ i < j + 1" "h" "g'" "j" { assumption } { assumption } { assumption } { intro; arith } { assumption }
      { intro; apply same { assumption } { intro; have be "bench a D x" { unfold [bench_def]; split >> arith }; absurd } }
      { assumption }
      { intro; split { intro; by_cases "i = j" { right; assumption } { left; split >> arith } } { intro; have two "g <= i /\ i < j \/ i = j" { assumption }; cases two { split >> arith } { split >> arith } } } } }
qed

theorem own_all: !f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv c e P g d. world f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv ==> finishes f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv c e P ==> small e ==> owning f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv c e P g d
proof
  intro; gen "d"; apply num_induct { apply own_none >> assumption } { intro; have q "SUC n' = n' + 1" { arith }; rewrite [q]; apply own_step >> assumption }
qed

theorem phase_first: !f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv c e P g s z y h nf vf B out gave. world f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv ==> finishes f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv c e P ==> small e ==> desk s b n fr a e ==> s 23 = g ==> g <= n ==> anchored b L a e c h ==> posts b fr 0 g h ==>
  crewed b L (kids p kr kz kc kn kv) RP WP Rn Wn c 0 g B out gave ==> tide b L n a D Rn Wn Good m0 (\i. F) h ==> drives f act (polls f (resign act)) P B (Mach s z y (p + 124) h nf vf) out gave
proof
  intro; have w "world f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv" { assumption }; unfold_at w [world_def]; have wo "world f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv" { assumption }
  have ow "owning f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv c e P g (DIFF n g)" { apply own_all >> assumption }; unfold_at ow [owning_def]
  have go "!j s z y h nf vf B out gave. j + DIFF n g = n ==> g <= j ==> desk s b n fr a e ==> s 20 = j ==> s 23 = g ==> anchored b L a e c h ==> posts b fr 0 g h ==> crewed b L (kids p kr kz kc kn kv) RP WP Rn Wn c 0 g B out gave ==> tide b L n a D Rn Wn Good m0 (\i. g <= i /\ i < j) h ==> drives f act (polls f (resign act)) P B (Mach s z y (p + 128) h nf vf) out gave" { assumption }
  apply drives_code; apply seg_first "p" "b" "n" "fr" "a" "e" "g" { assumption } { assumption } { assumption } { assumption }
  have df1 "g + DIFF n g = n" { have y "n = g + DIFF n g" { apply arith_diff_ge; assumption }; arith }
  intro; apply leave; apply go "g" { assumption } { arith } { assumption } { assumption } { assumption } { assumption } { assumption } { assumption }
  apply tide_eq "b" "L" "n" "a" "D" "Rn" "Wn" "Good" "m0" "\i. F" { assumption } { intro; split { intro; arith } { intro; absurd } }
qed

define slot b i fr h = store 8 (store 8 h (b + i * 131072 + 512) i) (b + i * 131072 + 520) fr;

theorem slot_away: !b i fr h x. ~slip b i x ==> slot b i fr h x = h x
proof
  intro; rewrite [slot_def]
  have e1 "store 8 (store 8 h (b + i * 131072 + 512) i) (b + i * 131072 + 520) fr x = store 8 h (b + i * 131072 + 512) i x" { apply store_away; intro; have y "slip b i x" { unfold [slip_def]; split >> arith }; absurd }
  have e2 "store 8 h (b + i * 131072 + 512) i x = h x" { apply store_away; intro; have y "slip b i x" { unfold [slip_def]; split >> arith }; absurd }
  rewrite [e1, e2]
qed

theorem slot_told: !b i fr h. i < WORD ==> fr < WORD ==> told b fr i (slot b i fr h)
proof
  intro; unfold [told_def]; rewrite [slot_def]
  have e1 "load 8 (store 8 (store 8 h (b + i * 131072 + 512) i) (b + i * 131072 + 520) fr) (b + i * 131072 + 512) = load 8 (store 8 h (b + i * 131072 + 512) i) (b + i * 131072 + 512)" { apply load_far; arith }
  have e2 "load 8 (store 8 h (b + i * 131072 + 512) i) (b + i * 131072 + 512) = i" { apply load_hit; assumption }
  split { rewrite [e1, e2] } { apply load_hit; assumption }
qed

theorem slot_keeps: !f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv c e i h. world f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv ==> i < L ==> i < n ==> anchored b L a e c h ==> posts b fr 0 i h ==> tide b L n a D Rn Wn Good m0 (\i. F) h ==>
  anchored b L a e c (slot b i fr h) /\ posts b fr 0 (i + 1) (slot b i fr h) /\ tide b L n a D Rn Wn Good m0 (\i. F) (slot b i fr h)
proof
  intro; have st "site b L n fr a D RP WP Rn Wn" { apply world_site "f" "act" "p" "d1" "d2" "ds" "df" "b" "L" "n" "fr" "a" "D" "RP" "WP" "Rn" "Wn" "S" "Good" "m0" "kr" "kz" "kc" "kn" "kv"; assumption }; unfold_at st [site_def]
  have inp "!x. slip b i x ==> plot b L x" { intro; have sl "slip b i x" { assumption }; unfold_at sl [slip_def]; unfold [plot_def]; split >> arith }
  have tb "!x. bench a D x ==> RP x /\ WP x /\ ~plot b L x" { assumption }
  conjs
  { apply anchored_same "b" "L" "a" "e" "c" "h" { assumption }
    { intro; apply slot_away; intro; have pl "plot b L x" { apply inp; assumption }; have be "bench a D x" { unfold [bench_def]; split >> arith }; have r2 "RP x /\ WP x /\ ~plot b L x" { apply tb; assumption }; cases r2; absurd }
    { intro; apply slot_away; intro; have sl "slip b i x" { assumption }; unfold_at sl [slip_def]; arith } }
  { unfold [posts_def]; intro; by_cases "r = i" { have e "r = i" { assumption }; rewrite [e]; apply slot_told >> arith }
    { apply told_same "b" "fr" "r" "h" { have y "posts b fr 0 i h" { assumption }; unfold_at y [posts_def]; have y2 "!r. 0 <= r ==> r < i ==> told b fr r h" { assumption }; apply y2 >> arith }
      { intro; apply slot_away; intro; have sl "slip b i x" { assumption }; have sm "slip b r x" { assumption }; unfold_at sl [slip_def]; unfold_at sm [slip_def]; arith } } }
  { apply tide_same "f" "act" "p" "d1" "d2" "ds" "df" "b" "L" "n" "fr" "a" "D" "RP" "WP" "Rn" "Wn" "S" "Good" "m0" "kr" "kz" "kc" "kn" "kv" "\i. F" "h" { assumption } { assumption } { intro; apply slot_away; intro; have pl "plot b L x" { apply inp; assumption }; absurd }
    { intro; rewrite [slot_def]; apply byte_store; apply byte_store; assumption } }
qed

theorem give_rights: !f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv c i B out gave. world f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv ==> crewed b L (kids p kr kz kc kn kv) RP WP Rn Wn c 0 i B out gave ==> i < L ==> i < n ==>
  (!x. kid_reads b Rn Wn i x ==> may_see B out x) /\ (!x. kid_writes b Wn i x \/ slip b i x ==> may_set B out x)
proof
  intro; have st "site b L n fr a D RP WP Rn Wn" { apply world_site "f" "act" "p" "d1" "d2" "ds" "df" "b" "L" "n" "fr" "a" "D" "RP" "WP" "Rn" "Wn" "S" "Good" "m0" "kr" "kz" "kc" "kn" "kv"; assumption }; unfold_at st [site_def]
  have in1 "!j x. j < n ==> Rn j x \/ Wn j x ==> RP x /\ ~plot b L x /\ ~bench a D x" { assumption }
  have lone "!i k x. i < n ==> k < n ==> ~(i = k) ==> Wn i x ==> ~Rn k x /\ ~Wn k x" { assumption }
  have own "!r x. r < L ==> slip b r x \/ nest b r x ==> RP x /\ WP x" { assumption }
  have pls "!r x. r < L ==> slip b r x ==> plot b L x" { intro; have sl "slip b r x" { assumption }; unfold_at sl [slip_def]; unfold [plot_def]; split >> arith }
  have pln "!r x. r < L ==> nest b r x ==> plot b L x" { intro; have sl "nest b r x" { assumption }; unfold_at sl [nest_def]; unfold [plot_def]; split >> arith }
  have offp "!j x. j < n ==> Rn j x \/ Wn j x ==> plot b L x ==> F" { intro; have y "RP x /\ ~plot b L x /\ ~bench a D x" { apply in1 "j" >> assumption }; cases y; absurd }
  have s1 "!r x. r < i ==> slip b i x ==> slip b r x \/ nest b r x ==> F" { intro; have sl "slip b i x" { assumption }; unfold_at sl [slip_def]; have two "slip b r x \/ nest b r x" { assumption }; cases two { have sm "slip b r x" { assumption }; unfold_at sm [slip_def]; arith } { have sm "nest b r x" { assumption }; unfold_at sm [nest_def]; arith } }
  have s2 "!r x. r < i ==> nest b i x ==> slip b r x \/ nest b r x ==> F" { intro; have sl "nest b i x" { assumption }; unfold_at sl [nest_def]; have two "slip b r x \/ nest b r x" { assumption }; cases two { have sm "slip b r x" { assumption }; unfold_at sm [slip_def]; arith } { have sm "nest b r x" { assumption }; unfold_at sm [nest_def]; arith } }
  split
  { intro; have kr1 "kid_reads b Rn Wn i x" { assumption }; unfold_at kr1 [kid_reads_def]; have four "Rn i x \/ Wn i x \/ slip b i x \/ nest b i x" { assumption }
    apply crewed_see "b" "L" "(kids p kr kz kc kn kv)" "RP" "WP" "Rn" "Wn" "c" "0" "i" "B" "out" "gave" { assumption }
    { cases four { have y "RP x /\ ~plot b L x /\ ~bench a D x" { apply in1 "i" { assumption } { left; assumption } }; cases y; assumption } { have y "RP x /\ ~plot b L x /\ ~bench a D x" { apply in1 "i" { assumption } { right; assumption } }; cases y; assumption } { have y "RP x /\ WP x" { apply own "i" { assumption } { left; assumption } }; cases y; assumption } { have y "RP x /\ WP x" { apply own "i" { assumption } { right; assumption } }; cases y; assumption } }
    { intro; intro; have rl "r < L" { arith }; have rn "r < n" { arith }; have kw "kid_writes b Wn r x" { assumption }; unfold_at kw [kid_writes_def]; have two "Wn r x \/ nest b r x" { assumption }; cases two
      { have l1 "~Rn i x /\ ~Wn i x" { apply lone "r" "i" { assumption } { assumption } { intro; arith } { assumption } }; cases l1; cases four { absurd } { absurd } { apply offp "r" "x" { assumption } { right; assumption } { apply pls "i" >> assumption } } { apply offp "r" "x" { assumption } { right; assumption } { apply pln "i" >> assumption } } }
      { cases four { apply offp "i" "x" { assumption } { left; assumption } { apply pln "r" >> assumption } } { apply offp "i" "x" { assumption } { right; assumption } { apply pln "r" >> assumption } } { apply s1 "r" "x" { assumption } { assumption } { right; assumption } } { apply s2 "r" "x" { assumption } { assumption } { right; assumption } } } } }
  { intro; have kw0 "kid_writes b Wn i x \/ slip b i x" { assumption }; unfold_at kw0 [kid_writes_def]; have thr "(Wn i x \/ nest b i x) \/ slip b i x" { assumption }
    apply crewed_set "b" "L" "(kids p kr kz kc kn kv)" "RP" "WP" "Rn" "Wn" "c" "0" "i" "B" "out" "gave" { assumption }
    { cases thr { have y "!i x. i < n ==> Wn i x ==> WP x" { assumption }; apply y "i" >> assumption } { have y "RP x /\ WP x" { apply own "i" { assumption } { right; assumption } }; cases y; assumption } { have y "RP x /\ WP x" { apply own "i" { assumption } { left; assumption } }; cases y; assumption } }
    { intro; intro; have rl "r < L" { arith }; have rn "r < n" { arith }; have kw "kid_reads b Rn Wn r x" { assumption }; unfold_at kw [kid_reads_def]; have four "Rn r x \/ Wn r x \/ slip b r x \/ nest b r x" { assumption }
      cases thr
      { have l1 "~Rn r x /\ ~Wn r x" { apply lone "i" "r" { assumption } { assumption } { intro; arith } { assumption } }; cases l1; cases four { absurd } { absurd } { apply offp "i" "x" { assumption } { right; assumption } { apply pls "r" >> assumption } } { apply offp "i" "x" { assumption } { right; assumption } { apply pln "r" >> assumption } } }
      { have pp "plot b L x" { apply pln "i" >> assumption }; cases four { apply offp "r" "x" { assumption } { left; assumption } { assumption } } { apply offp "r" "x" { assumption } { right; assumption } { assumption } } { apply s2 "r" "x" { assumption } { assumption } { left; assumption } } { apply s2 "r" "x" { assumption } { assumption } { right; assumption } } }
      { have pp "plot b L x" { apply pls "i" >> assumption }; cases four { apply offp "r" "x" { assumption } { left; assumption } { assumption } } { apply offp "r" "x" { assumption } { right; assumption } { assumption } } { apply s1 "r" "x" { assumption } { assumption } { left; assumption } } { apply s1 "r" "x" { assumption } { assumption } { right; assumption } } } } }
qed

define vacant L c i B (gave:num -> bool) = !j. child B j ==> gave j ==> lap L j < c \/ lap L j = c /\ bay L j < i;

define sending f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv c e (P:pool -> mach -> (num -> bool) -> (num -> bool) -> bool) d =
  !i s z y h nf vf B out gave. i + d = L ==> i <= n ==> desk s b n fr a e ==> s 20 = L ==> s 23 = i ==> anchored b L a e c h ==> posts b fr 0 i h ==>
    crewed b L (kids p kr kz kc kn kv) RP WP Rn Wn c 0 i B out gave ==> vacant L c i B gave ==> tide b L n a D Rn Wn Good m0 (\i. F) h ==> drives f act (polls f (resign act)) P B (Mach s z y (p + 56) h nf vf) out gave;

theorem vacant_next: !L c i B C gave. vacant L c i B gave ==> child C = child B ==> i < L ==> 1 <= c ==> vacant L c (i + 1) C (UPDATE gave (seat L i c) T)
proof
  intro; unfold_at h1 [vacant_def]; unfold [vacant_def]; intro
  have s "bay L (seat L i c) = i /\ lap L (seat L i c) = c" { apply seat_places >> assumption }; cases s; have s1 "bay L (seat L i c) = i" { assumption }; have s2 "lap L (seat L i c) = c" { assumption }
  have g "UPDATE gave (seat L i c) T j" { assumption }; unfold_at g [set_true]; have two "j = seat L i c \/ gave j" { assumption }; cases two
  { have e "j = seat L i c" { assumption }; right; rewrite [e, s1, s2]; split { simp } { arith } }
  { have cj "child C j" { assumption }; have q "child C = child B" { assumption }; unfold_at cj [q]
    have y "!j. child B j ==> gave j ==> lap L j < c \/ lap L j = c /\ bay L j < i" { assumption }; have r "lap L j < c \/ lap L j = c /\ bay L j < i" { apply y >> assumption }; cases r { left; assumption } { right; split { assumption } { arith } } }
qed

theorem vacant_seat: !L c i B gave. vacant L c i B gave ==> i < L ==> 1 <= c ==> child B (seat L i c) ==> ~gave (seat L i c)
proof
  intro; intro; unfold_at h1 [vacant_def]
  have s "bay L (seat L i c) = i /\ lap L (seat L i c) = c" { apply seat_places >> assumption }; cases s; have s1 "bay L (seat L i c) = i" { assumption }; have s2 "lap L (seat L i c) = c" { assumption }
  have y "!j. child B j ==> gave j ==> lap L j < c \/ lap L j = c /\ bay L j < i" { assumption }; have r "lap L (seat L i c) < c \/ lap L (seat L i c) = c /\ bay L (seat L i c) < i" { apply y >> assumption }
  unfold_at r [s1, s2]; have r2 "c < c \/ c = c /\ i < i" { assumption }; cases r2 >> arith
qed

theorem start_part: !f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv c e P d i s z y h nf vf B out gave. world f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv ==> small e ==> sending f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv c e P d ==> 1 <= c ==> i + (d + 1) = L ==> i + 1 < n ==>
  desk s b n fr a e ==> s 20 = L ==> s 23 = i + 1 ==> s 9 = b + i * 131072 ==> s 1 = c ==> anchored b L a e c h ==> posts b fr 0 (i + 1) h ==>
  crewed b L (kids p kr kz kc kn kv) RP WP Rn Wn c 0 i B out gave ==> vacant L c i B gave ==> tide b L n a D Rn Wn Good m0 (\i. F) h ==> drives f act (polls f (resign act)) P B (Mach s z y (p + 116) h nf vf) out gave
proof
  intro; have w "world f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv" { assumption }; unfold_at w [world_def]; have wo "world f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv" { assumption }
  have st "site b L n fr a D RP WP Rn Wn" { assumption }; unfold_at st [site_def]; have il "i < L" { arith }; have im "i < n" { arith }
  have cr "crewed b L (kids p kr kz kc kn kv) RP WP Rn Wn c 0 i B out gave" { assumption }; have cw "c < WORD" { unfold_at cr [crewed_def]; assumption }; have cr2 "crewed b L (kids p kr kz kc kn kv) RP WP Rn Wn c 0 i B out gave" { assumption }
  have cb "child B (seat L i c)" { unfold_at cr [crewed_def]; have eb "B = yard b L (kids p kr kz kc kn kv) Rd Wr RP WP" { assumption }; rewrite [eb]; apply seat_child >> assumption }
  have ng "~gave (seat L i c)" { apply vacant_seat "L" "c" "i" "B" >> assumption }
  have gv "?C. kin gave B C /\ crewed b L (kids p kr kz kc kn kv) RP WP Rn Wn c 0 (i + 1) C (UPDATE out (seat L i c) T) (UPDATE gave (seat L i c) T) /\ kid_place b L (kids p kr kz kc kn kv) Rn Wn c i C /\ may_see C out = may_see B out /\ may_set C out = may_set B out"
  { apply crewed_give >> assumption }
  cases gv; have kc1 "child C = child B" { apply kin_child "gave"; assumption }
  have rr "(!x. kid_reads b Rn Wn i x ==> may_see B out x) /\ (!x. kid_writes b Wn i x \/ slip b i x ==> may_set B out x)" { apply give_rights "f" "act" "p" "d1" "d2" "ds" "df" "b" "L" "n" "fr" "a" "D" "RP" "WP" "Rn" "Wn" "S" "Good" "m0" "kr" "kz" "kc" "kn" "kv" "c" "i" "B" "out" "gave" >> assumption }; cases rr
  have sb "may_see C out = may_see B out" { assumption }; have wb "may_set C out = may_set B out" { assumption }
  have kp "kid_place b L (kids p kr kz kc kn kv) Rn Wn c i C" { assumption }; unfold_at kp [kid_place_def]; have kp2 "kid_place b L (kids p kr kz kc kn kv) Rn Wn c i C" { assumption }
  have sa "start_at C (seat L i c) = b + i * 131072" { assumption }; have nb "number C (seat L i c) = c" { assumption }; have pr "part_reads C (seat L i c) = kid_reads b Rn Wn i" { assumption }; have pw "part_writes C (seat L i c) = kid_writes b Wn i" { assumption }
  have km "kid_memory b fr Rn Wn m0 i h" { apply kid_ready "f" "act" "p" "d1" "d2" "ds" "df" "b" "L" "n" "fr" "a" "D" "RP" "WP" "Rn" "Wn" "S" "Good" "m0" "kr" "kz" "kc" "kn" "kv" "\i. F" "c" { assumption } { assumption } { assumption } { have y "posts b fr 0 (i + 1) h" { assumption }; unfold_at y [posts_def]; have y2 "!r. 0 <= r ==> r < i + 1 ==> told b fr r h" { assumption }; apply y2 >> arith } { assumption } { simp } }
  have ce "part_ends f act C (seat L i c) (resign act (seat L i c)) h /\ !e. part_run f act C (seat L i c) h e ==> Good i (memory e) /\ (!x. h x < 256 ==> memory e x < 256) /\ !x. ~kid_writes b Wn i x ==> memory e x = h x" { apply child_ends "f" "act" "p" "d1" "d2" "ds" "df" "b" "L" "n" "fr" "a" "D" "RP" "WP" "Rn" "Wn" "S" "Good" "m0" "kr" "kz" "kc" "kn" "kv" >> assumption }; cases ce
  have dc "decent f act" { assumption }; have kn1 "kin gave B C" { assumption }
  apply drives_give "f" "act" "resign act" "P" "B" "C" "Mach s z y (p + 116) h nf vf" "out" "gave" "seat L i c" { assumption } { assumption } { rewrite [kc1]; assumption } { assumption }
  { unfold [tells_word_def]; exists "1"; exists "9"; rewrite [counter_def, bank_def, sa, nb]; conjs { assumption } { assumption } { apply aget_small { arith } { assumption } { assumption } } }
  { rewrite [sb, pr]; unfold [covers_def]; assumption }
  { rewrite [wb, pw]; unfold [covers_def]; intro; have y "!x. kid_writes b Wn i x \/ slip b i x ==> may_set B out x" { assumption }; apply y; left; assumption }
  { rewrite [memory_def]; assumption }
  have ps "pass (Mach s z y (p + 116) h nf vf) = Mach s z y (p + 120) h nf vf" { have q "WADD (p + 116) 4 = p + 120" { apply wadd_small >> arith }; simp [pass_def, q] }
  rewrite [ps]; have cg "crew_give f d1 p" { assumption }; unfold_at cg [crew_give_def]
  apply drives_code; apply do_jump "18446744073709551552" "p + 56" { assumption } { have back "WADD (p + 56 + 64) 18446744073709551552 = p + 56 + 0" { apply pc_back { simp [WORD_def] } { arith } }; have ee "p + 56 + 64 = p + 120" { arith }; have zz "p + 56 + 0 = p + 56" { arith }; unfold_at back [ee, zz]; assumption }
  apply leave; have gg "sending f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv c e P d" { assumption }; unfold_at gg [sending_def]
  have go "!i s z y h nf vf B out gave. i + d = L ==> i <= n ==> desk s b n fr a e ==> s 20 = L ==> s 23 = i ==> anchored b L a e c h ==> posts b fr 0 i h ==> crewed b L (kids p kr kz kc kn kv) RP WP Rn Wn c 0 i B out gave ==> vacant L c i B gave ==> tide b L n a D Rn Wn Good m0 (\i. F) h ==> drives f act (polls f (resign act)) P B (Mach s z y (p + 56) h nf vf) out gave" { assumption }
  apply go "i + 1" { arith } { arith } { assumption } { assumption } { assumption } { assumption } { assumption } { assumption } { apply vacant_next "L" "c" "i" "B" >> assumption } { assumption }
qed

theorem give_step: !f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv c e P d. world f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv ==> finishes f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv c e P ==> small e ==> 1 <= c ==> 0 < L ==> d = 0 \/ (?k. d = k + 1 /\ sending f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv c e P k) ==> sending f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv c e P d
proof
  intro; have w "world f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv" { assumption }; unfold_at w [world_def]; have wo "world f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv" { assumption }
  have st "site b L n fr a D RP WP Rn Wn" { assumption }; unfold_at st [site_def]; unfold [sending_def]; intro
  have cr "crewed b L (kids p kr kz kc kn kv) RP WP Rn Wn c 0 i B out gave" { assumption }; have hl "i <= L" { arith }; have cw "c < WORD" { have z "crewed b L (kids p kr kz kc kn kv) RP WP Rn Wn c 0 i B out gave" { assumption }; unfold_at z [crewed_def]; assumption }
  have an "anchored b L a e c h" { assumption }
  apply drives_code; apply seg_give "p" "d1" "b" "n" "fr" "a" "e" "L" "i" "c" "ds" { assumption } { assumption } { assumption } { assumption } { assumption } { arith } { assumption } { assumption } { assumption }
  { intro; have sk "anchored b L a e c (slot b i fr h) /\ posts b fr 0 (i + 1) (slot b i fr h) /\ tide b L n a D Rn Wn Good m0 (\i. F) (slot b i fr h)" { apply slot_keeps "f" "act" "p" "d1" "d2" "ds" "df" "b" "L" "n" "fr" "a" "D" "RP" "WP" "Rn" "Wn" "S" "Good" "m0" "kr" "kz" "kc" "kn" "kv" { assumption } { assumption } { arith } { assumption } { assumption } { assumption } }; cases sk
    have sc "able (may_see B out) (b + 256) 8 /\ load 8 (slot b i fr h) (b + 256) = c" { apply seen_count "f" "act" "p" "d1" "d2" "ds" "df" "b" "L" "n" "fr" "a" "D" "RP" "WP" "Rn" "Wn" "S" "Good" "m0" "kr" "kz" "kc" "kn" "kv" "c" "0" "i" "B" "out" "gave" "e" { assumption } { assumption } { assumption } { assumption } { assumption } }; unfold_at sc [slot_def]
    have rr "(!x. kid_reads b Rn Wn i x ==> may_see B out x) /\ (!x. kid_writes b Wn i x \/ slip b i x ==> may_set B out x)" { apply give_rights "f" "act" "p" "d1" "d2" "ds" "df" "b" "L" "n" "fr" "a" "D" "RP" "WP" "Rn" "Wn" "S" "Good" "m0" "kr" "kz" "kc" "kn" "kv" "c" "i" "B" "out" "gave" { assumption } { assumption } { assumption } { arith } }; cases rr
    conjs { unfold [able_def]; intro; have y "!x. kid_writes b Wn i x \/ slip b i x ==> may_set B out x" { assumption }; apply y; right; unfold [slip_def]; split >> arith } { assumption } { assumption } { assumption } }
  { intro; apply leave; apply phase_first "f" "act" "p" "d1" "d2" "ds" "df" "b" "L" "n" "fr" "a" "D" "RP" "WP" "Rn" "Wn" "S" "Good" "m0" "kr" "kz" "kc" "kn" "kv" "c" "e" "P" "i" >> assumption }
  { intro; have sk "anchored b L a e c (slot b i fr h) /\ posts b fr 0 (i + 1) (slot b i fr h) /\ tide b L n a D Rn Wn Good m0 (\i. F) (slot b i fr h)" { apply slot_keeps "f" "act" "p" "d1" "d2" "ds" "df" "b" "L" "n" "fr" "a" "D" "RP" "WP" "Rn" "Wn" "S" "Good" "m0" "kr" "kz" "kc" "kn" "kv" { assumption } { assumption } { arith } { assumption } { assumption } { assumption } }; cases sk
    have fold "store 8 (store 8 h (b + i * 131072 + 512) i) (b + i * 131072 + 520) fr = slot b i fr h" { rewrite [slot_def] }; rewrite [fold]; apply leave
    have ds1 "desk s' b n fr a e" { assumption }; note dq desk_is "s'" "b" "n" "fr" "a" "e"; have dv "s' 19 = b /\ s' 21 = n /\ s' 22 = fr /\ s' 31 = a" { apply dq; assumption }; cases dv
    have s30 "s' 30 = p + 100" { assumption }; have s20 "s' 20 = L" { assumption }; have s23 "s' 23 = i" { assumption }
    apply call_through "f" "act" "p" "d1" "d2" "ds" "df" "b" "L" "n" "fr" "a" "D" "RP" "WP" "Rn" "Wn" "S" "Good" "m0" "kr" "kz" "kc" "kn" "kv" "P" "c" "0" "i" "B" "out" "gave" "s'" { assumption } { assumption } { assumption } { assumption } { assumption }
    intro; rewrite [s30]
    have ov "desk t b n fr a e /\ t 20 = s' 20 /\ t 23 = s' 23 /\ t 30 = s' 30" { apply desk_over >> assumption }; cases ov
    have t20 "t 20 = L" { have y "t 20 = s' 20" { assumption }; rewrite [y]; assumption }; have t23 "t 23 = i" { have y "t 23 = s' 23" { assumption }; rewrite [y]; assumption }
    have mk "tide b L n a D Rn Wn Good m0 (\i. F) m /\ anchored b L a e c m /\ posts b fr 0 (i + 1) m" { apply mild_keeps "f" "act" "p" "d1" "d2" "ds" "df" "b" "L" "n" "fr" "a" "D" "RP" "WP" "Rn" "Wn" "S" "Good" "m0" "kr" "kz" "kc" "kn" "kv" "\i. F" "e" "c" "0" "i + 1" "slot b i fr h" { assumption } { arith } { assumption } { assumption } { assumption } { assumption } }; cases mk
    have pi "posts b fr 0 i m" { have y "posts b fr 0 (i + 1) m" { assumption }; unfold_at y [posts_def]; have y2 "!r. 0 <= r ==> r < i + 1 ==> told b fr r m" { assumption }; unfold [posts_def]; intro; apply y2 { assumption } { arith } }
    have sc "able (may_see B out) (b + 256) 8 /\ load 8 m (b + 256) = c" { apply seen_count "f" "act" "p" "d1" "d2" "ds" "df" "b" "L" "n" "fr" "a" "D" "RP" "WP" "Rn" "Wn" "S" "Good" "m0" "kr" "kz" "kc" "kn" "kv" "c" "0" "i" "B" "out" "gave" "e" { assumption } { assumption } { assumption } { assumption } { assumption } }; cases sc
    apply drives_code; apply seg_spawned "p" "d1" "b" "n" "fr" "a" "e" "L" "i" "c" { assumption } { assumption } { assumption } { assumption } { assumption } { arith } { assumption } { assumption } { assumption } { assumption }
    { apply leave; apply phase_first "f" "act" "p" "d1" "d2" "ds" "df" "b" "L" "n" "fr" "a" "D" "RP" "WP" "Rn" "Wn" "S" "Good" "m0" "kr" "kz" "kc" "kn" "kv" "c" "e" "P" "i" >> assumption }
    { intro; apply leave; have two "d = 0 \/ (?k. d = k + 1 /\ sending f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv c e P k)" { assumption }; cases two { arith } { apply start_part "f" "act" "p" "d1" "d2" "ds" "df" "b" "L" "n" "fr" "a" "D" "RP" "WP" "Rn" "Wn" "S" "Good" "m0" "kr" "kz" "kc" "kn" "kv" "c" "e" "P" "k" "i" >> { assumption | arith } } } }
qed

theorem give_all: !f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv c e P d. world f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv ==> finishes f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv c e P ==> small e ==> 1 <= c ==> 0 < L ==> sending f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv c e P d
proof
  intro; gen "d"; apply num_induct { apply give_step { assumption } { assumption } { assumption } { assumption } { assumption } { left; simp } }
  { intro; have q "SUC n' = n' + 1" { arith }; rewrite [q]; apply give_step { assumption } { assumption } { assumption } { assumption } { assumption } { right; exists "n'"; split { simp } { assumption } } }
qed

theorem crewed_later: !b L kid RP WP Rn Wn c d B gave. crewed b L kid RP WP Rn Wn c 0 0 B blank gave ==> c <= d ==> d < WORD ==> crewed b L kid RP WP Rn Wn d 0 0 B blank gave
proof
  intro; unfold_at h1 [crewed_def]; unfold [crewed_def]; exists "Rd"; exists "Wr"; conjs
  { assumption } { ext; rewrite [blank_def]; split { intro; absurd } { intro; arith } } { assumption } { simp } { assumption } { intro; arith }
  { intro; have y "!j. child B j ==> gave j ==> lap L j <= c" { assumption }; have r "lap L j <= c" { apply y >> assumption }; arith } { intro; have no "~blank j" { apply blank_is }; absurd }
qed

theorem pushed_away: !h a r x. ~(a <= x /\ x < a + 64) ==> pushed h a r x = h x
proof
  intro; have no "!o. o + 8 <= 64 ==> ~(a + o <= x /\ x < a + o + 8)" { intro; intro; have y "a <= x /\ x < a + 64" { split >> arith }; absurd }
  have n0 "~(a <= x /\ x < a + 8)" { intro; have y "a <= x /\ x < a + 64" { split >> arith }; absurd }
  have st "!o m v. o + 8 <= 64 ==> store 8 m (a + o) v x = m x" { intro; apply store_away; apply no; assumption }
  have s0 "!m v. store 8 m a v x = m x" { intro; apply store_away; assumption }
  have s1 "!m v. store 8 m (a + 8) v x = m x" { intro; apply st; arith }; have s2 "!m v. store 8 m (a + 16) v x = m x" { intro; apply st; arith }; have s3 "!m v. store 8 m (a + 24) v x = m x" { intro; apply st; arith }
  have s4 "!m v. store 8 m (a + 32) v x = m x" { intro; apply st; arith }; have s5 "!m v. store 8 m (a + 40) v x = m x" { intro; apply st; arith }; have s6 "!m v. store 8 m (a + 48) v x = m x" { intro; apply st; arith }; have s7 "!m v. store 8 m (a + 56) v x = m x" { intro; apply st; arith }
  rewrite [pushed_def, s7, s6, s5, s4, s3, s2, s1, s0]
qed

theorem pushed_small: !h a r x. h x < 256 ==> pushed h a r x < 256
proof intro; rewrite [pushed_def]; repeat { apply byte_store }; assumption qed

theorem pushed_shelf: !h a r. small r ==> shelved (pushed h a r) a r
proof
  intro; unfold_at h1 [small_def]
  have g0 "!m. load 8 (store 8 m (a) (r 29)) (a) = r 29" { intro; apply load_hit; assumption }
  have f01 "!m v. load 8 (store 8 m (a + 8) v) (a) = load 8 m (a)" { intro; apply load_far; arith }
  have f02 "!m v. load 8 (store 8 m (a + 16) v) (a) = load 8 m (a)" { intro; apply load_far; arith }
  have f03 "!m v. load 8 (store 8 m (a + 24) v) (a) = load 8 m (a)" { intro; apply load_far; arith }
  have f04 "!m v. load 8 (store 8 m (a + 32) v) (a) = load 8 m (a)" { intro; apply load_far; arith }
  have f05 "!m v. load 8 (store 8 m (a + 40) v) (a) = load 8 m (a)" { intro; apply load_far; arith }
  have f06 "!m v. load 8 (store 8 m (a + 48) v) (a) = load 8 m (a)" { intro; apply load_far; arith }
  have f07 "!m v. load 8 (store 8 m (a + 56) v) (a) = load 8 m (a)" { intro; apply load_far; arith }
  have g1 "!m. load 8 (store 8 m (a + 8) (r 30)) (a + 8) = r 30" { intro; apply load_hit; assumption }
  have f12 "!m v. load 8 (store 8 m (a + 16) v) (a + 8) = load 8 m (a + 8)" { intro; apply load_far; arith }
  have f13 "!m v. load 8 (store 8 m (a + 24) v) (a + 8) = load 8 m (a + 8)" { intro; apply load_far; arith }
  have f14 "!m v. load 8 (store 8 m (a + 32) v) (a + 8) = load 8 m (a + 8)" { intro; apply load_far; arith }
  have f15 "!m v. load 8 (store 8 m (a + 40) v) (a + 8) = load 8 m (a + 8)" { intro; apply load_far; arith }
  have f16 "!m v. load 8 (store 8 m (a + 48) v) (a + 8) = load 8 m (a + 8)" { intro; apply load_far; arith }
  have f17 "!m v. load 8 (store 8 m (a + 56) v) (a + 8) = load 8 m (a + 8)" { intro; apply load_far; arith }
  have g2 "!m. load 8 (store 8 m (a + 16) (r 19)) (a + 16) = r 19" { intro; apply load_hit; assumption }
  have f23 "!m v. load 8 (store 8 m (a + 24) v) (a + 16) = load 8 m (a + 16)" { intro; apply load_far; arith }
  have f24 "!m v. load 8 (store 8 m (a + 32) v) (a + 16) = load 8 m (a + 16)" { intro; apply load_far; arith }
  have f25 "!m v. load 8 (store 8 m (a + 40) v) (a + 16) = load 8 m (a + 16)" { intro; apply load_far; arith }
  have f26 "!m v. load 8 (store 8 m (a + 48) v) (a + 16) = load 8 m (a + 16)" { intro; apply load_far; arith }
  have f27 "!m v. load 8 (store 8 m (a + 56) v) (a + 16) = load 8 m (a + 16)" { intro; apply load_far; arith }
  have g3 "!m. load 8 (store 8 m (a + 24) (r 20)) (a + 24) = r 20" { intro; apply load_hit; assumption }
  have f34 "!m v. load 8 (store 8 m (a + 32) v) (a + 24) = load 8 m (a + 24)" { intro; apply load_far; arith }
  have f35 "!m v. load 8 (store 8 m (a + 40) v) (a + 24) = load 8 m (a + 24)" { intro; apply load_far; arith }
  have f36 "!m v. load 8 (store 8 m (a + 48) v) (a + 24) = load 8 m (a + 24)" { intro; apply load_far; arith }
  have f37 "!m v. load 8 (store 8 m (a + 56) v) (a + 24) = load 8 m (a + 24)" { intro; apply load_far; arith }
  have g4 "!m. load 8 (store 8 m (a + 32) (r 21)) (a + 32) = r 21" { intro; apply load_hit; assumption }
  have f45 "!m v. load 8 (store 8 m (a + 40) v) (a + 32) = load 8 m (a + 32)" { intro; apply load_far; arith }
  have f46 "!m v. load 8 (store 8 m (a + 48) v) (a + 32) = load 8 m (a + 32)" { intro; apply load_far; arith }
  have f47 "!m v. load 8 (store 8 m (a + 56) v) (a + 32) = load 8 m (a + 32)" { intro; apply load_far; arith }
  have g5 "!m. load 8 (store 8 m (a + 40) (r 22)) (a + 40) = r 22" { intro; apply load_hit; assumption }
  have f56 "!m v. load 8 (store 8 m (a + 48) v) (a + 40) = load 8 m (a + 40)" { intro; apply load_far; arith }
  have f57 "!m v. load 8 (store 8 m (a + 56) v) (a + 40) = load 8 m (a + 40)" { intro; apply load_far; arith }
  have g6 "!m. load 8 (store 8 m (a + 48) (r 23)) (a + 48) = r 23" { intro; apply load_hit; assumption }
  have f67 "!m v. load 8 (store 8 m (a + 56) v) (a + 48) = load 8 m (a + 48)" { intro; apply load_far; arith }
  have g7 "!m. load 8 (store 8 m (a + 56) (r 15)) (a + 56) = r 15" { intro; apply load_hit; assumption }
  unfold [shelved_def]; rewrite [pushed_def, g0, f01, f02, f03, f04, f05, f06, f07, g1, f12, f13, f14, f15, f16, f17, g2, f23, f24, f25, f26, f27, g3, f34, f35, f36, f37, g4, f45, f46, f47, g5, f56, f57, g6, f67, g7]; conjs >> simp
qed

theorem crew_runs: !f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv P v words r z y nf vf B gave. world f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv ==> (!c. v <= c ==> c <= v + 1 ==> c < WORD ==> finishes f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv c r P) ==> small r ==>
  r 31 = a + 64 ==> r 0 = b ==> r 1 = words ==> r 2 = n ==> r 3 = fr ==> words < WORD ==> DIV words 16384 = L ==> v < WORD ==> (0 < L ==> load 8 m0 (b + 256) = v) ==>
  crewed b L (kids p kr kz kc kn kv) RP WP Rn Wn v 0 0 B blank gave ==> drives f act (polls f (resign act)) P B (Mach r z y p m0 nf vf) blank gave
proof
  intro; have w "world f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv" { assumption }; unfold_at w [world_def]; have wo "world f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv" { assumption }
  have st "site b L n fr a D RP WP Rn Wn" { assumption }; unfold_at st [site_def]
  have rb "!x. bench a D x ==> may_see B blank x /\ may_set B blank x" { apply able_bench "f" "act" "p" "d1" "d2" "ds" "df" "b" "L" "n" "fr" "a" "D" "RP" "WP" "Rn" "Wn" "S" "Good" "m0" "kr" "kz" "kc" "kn" "kv" "v" "0" "0" "B" "blank" "gave" { assumption } { assumption } { arith } }
  have tb "!x. bench a D x ==> RP x /\ WP x /\ ~plot b L x" { assumption }
  have in1 "!j x. j < n ==> Rn j x \/ Wn j x ==> RP x /\ ~plot b L x /\ ~bench a D x" { assumption }
  have lw "DIV words 16384 = L" { assumption }
  have pp "!x. plot b L x ==> pushed m0 a r x = m0 x" { intro; apply pushed_away; intro; have be "bench a D x" { unfold [bench_def]; split >> arith }; have r2 "RP x /\ WP x /\ ~plot b L x" { apply tb; assumption }; cases r2; absurd }
  have pb "!x. ~bench a D x ==> pushed m0 a r x = m0 x" { intro; apply pushed_away; intro; have be "bench a D x" { unfold [bench_def]; split >> arith }; absurd }
  have cnt "0 < L ==> load 8 (pushed m0 a r) (b + 256) = v" { intro; have e "load 8 (pushed m0 a r) (b + 256) = load 8 m0 (b + 256)" { apply load_agree; intro; apply pp; unfold [plot_def]; split >> arith }; rewrite [e]; have y "0 < L ==> load 8 m0 (b + 256) = v" { assumption }; apply y; assumption }
  have t0 "tide b L n a D Rn Wn Good m0 (\i. F) (pushed m0 a r)" { unfold [tide_def]; conjs { intro; absurd } { intro; apply pb; have i1 "RP x /\ ~plot b L x /\ ~bench a D x" { apply in1 "i" >> assumption }; cases i1; assumption } { intro; apply pb; assumption } { intro; apply pushed_small; assumption } }
  have a0 "shelved (pushed m0 a r) a r" { apply pushed_shelf; assumption }
  have ab "able (may_see B blank) (b + 256) 8 /\ able (may_set B blank) (b + 256) 8 \/ L = 0"
  { by_cases "L = 0" { right; assumption } { left; have g "!x. b + 256 <= x ==> x < b + 264 ==> may_see B blank x /\ may_set B blank x" { apply able_count "f" "act" "p" "d1" "d2" "ds" "df" "b" "L" "n" "fr" "a" "D" "RP" "WP" "Rn" "Wn" "S" "Good" "m0" "kr" "kz" "kc" "kn" "kv" "v" "0" "0" "B" "blank" "gave" { assumption } { assumption } { arith } { arith } }
      split { unfold [able_def]; intro; have q "may_see B blank (b + 256 + j) /\ may_set B blank (b + 256 + j)" { apply g >> arith }; cases q; assumption } { unfold [able_def]; intro; have q "may_see B blank (b + 256 + j) /\ may_set B blank (b + 256 + j)" { apply g >> arith }; cases q; assumption } } }
  apply drives_code; apply seg_open "p" "a" "b" "n" "fr" "words" "v" { assumption } { assumption } { assumption } { assumption } { assumption }
  { unfold [able_def]; intro; have q "may_see B blank (a + j) /\ may_set B blank (a + j)" { apply rb; unfold [bench_def]; split >> arith }; cases q; assumption }
  { assumption } { assumption } { assumption } { assumption } { assumption } { assumption }
  { rewrite [lw]; intro; have q "able (may_see B blank) (b + 256) 8 /\ able (may_set B blank) (b + 256) 8" { cases ab { split >> assumption } { absurd } }; cases q; conjs { assumption } { assumption } { arith } { apply cnt; arith } { assumption } }
  { intro; apply leave; apply phase_first "f" "act" "p" "d1" "d2" "ds" "df" "b" "L" "n" "fr" "a" "D" "RP" "WP" "Rn" "Wn" "S" "Good" "m0" "kr" "kz" "kc" "kn" "kv" "v" "r" "P" "0" { assumption } { have y "!c. v <= c ==> c <= v + 1 ==> c < WORD ==> finishes f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv c r P" { assumption }; apply y { arith } { arith } { assumption } } { assumption } { assumption } { assumption } { arith } { unfold [anchored_def]; split { assumption } { assumption } } { unfold [posts_def]; intro; arith } { assumption } { assumption } }
  { rewrite [lw]; intro; have lp "0 < L" { arith }; apply leave
    have off "!x. ~(b + 256 <= x /\ x < b + 264) ==> store 8 (pushed m0 a r) (b + 256) (v + 1) x = pushed m0 a r x" { intro; apply store_away; intro; have y "b + 256 <= x /\ x < b + 264" { split >> arith }; absurd }
    have se "sending f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv (v + 1) r P L" { apply give_all { assumption } { have y "!c. v <= c ==> c <= v + 1 ==> c < WORD ==> finishes f act p d1 d2 ds df b L n fr a D RP WP Rn Wn S Good m0 kr kz kc kn kv c r P" { assumption }; apply y { arith } { arith } { assumption } } { assumption } { arith } { assumption } }; unfold_at se [sending_def]
    have go "!i s z y h nf vf B out gave. i + L = L ==> i <= n ==> desk s b n fr a r ==> s 20 = L ==> s 23 = i ==> anchored b L a r (v + 1) h ==> posts b fr 0 i h ==> crewed b L (kids p kr kz kc kn kv) RP WP Rn Wn (v + 1) 0 i B out gave ==> vacant L (v + 1) i B gave ==> tide b L n a D Rn Wn Good m0 (\i. F) h ==> drives f act (polls f (resign act)) P B (Mach s z y (p + 56) h nf vf) out gave" { assumption }
    apply go "0" { arith } { arith } { assumption } { assumption } { assumption }
    { unfold [anchored_def]; split
      { have aa "anchored b 0 a r v (store 8 (pushed m0 a r) (b + 256) (v + 1))" { apply anchored_same "b" "0" "a" "r" "v" "pushed m0 a r" { unfold [anchored_def]; split { assumption } { simp } }
          { intro; apply off; intro; have be "bench a D x" { unfold [bench_def]; split >> arith }; have r2 "RP x /\ WP x /\ ~plot b L x" { apply tb; assumption }; cases r2; have pl "plot b L x" { unfold [plot_def]; split >> arith }; absurd }
          { intro; have no "~(0 < 0)" { simp }; absurd } }; unfold_at aa [anchored_def]; assumption }
      { intro; apply load_hit; assumption } }
    { unfold [posts_def]; intro; arith }
    { apply crewed_later "b" "L" "(kids p kr kz kc kn kv)" "RP" "WP" "Rn" "Wn" "v" { assumption } { arith } { assumption } }
    { unfold [vacant_def]; intro; left; have z "crewed b L (kids p kr kz kc kn kv) RP WP Rn Wn v 0 0 B blank gave" { assumption }; unfold_at z [crewed_def]; have y "!j. child B j ==> gave j ==> lap L j <= v" { assumption }; have q "lap L j <= v" { apply y >> assumption }; arith }
    { apply tide_same "f" "act" "p" "d1" "d2" "ds" "df" "b" "L" "n" "fr" "a" "D" "RP" "WP" "Rn" "Wn" "S" "Good" "m0" "kr" "kz" "kc" "kn" "kv" "\i. F" "pushed m0 a r" { assumption } { assumption } { intro; apply off; intro; have pl "plot b L x" { unfold [plot_def]; split >> arith }; absurd }
      { intro; apply byte_store; assumption } } }
qed
