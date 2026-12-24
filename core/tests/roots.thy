theorem square_next: !k. (k + 1) * (k + 1) = k * k + 2 * k + 1
proof intro; ring qed

theorem square_grows: !j k. j <= k ==> j * j <= k * k
proof
  intro
  have left "j * j <= j * k" { apply arith_le_mul; assumption }
  have right "k * j <= k * k" { apply arith_le_mul; assumption }
  have turn "j * k = k * j" { ring }
  arith
qed

theorem root_exists: !n. ?k. k * k <= n /\ n < (k + 1) * (k + 1)
proof
  apply num_induct
  { exists "0"; split { arith } { arith } }
  { intro
    have next "(k + 1) * (k + 1) = k * k + 2 * k + 1" { apply square_next }
    have more "(k + 1 + 1) * (k + 1 + 1) = (k + 1) * (k + 1) + 2 * (k + 1) + 1" { apply square_next }
    cases "SUC n < (k + 1) * (k + 1)"
    { exists "k"; split { arith } { assumption } }
    { exists "k + 1"; split { arith } { rewrite [more]; arith } } }
qed

theorem root_once: !n j k. j * j <= n ==> n < (k + 1) * (k + 1) ==> j <= k
proof
  intro
  cases "j <= k" { assumption }
  { have w "k + 1 <= j" { arith }
    have g "(k + 1) * (k + 1) <= j * j" { apply square_grows; assumption }
    arith }
qed

theorem fisq_root: !n. fisq n * fisq n <= n /\ n < (fisq n + 1) * (fisq n + 1)
proof
  intro; unfold [fisq_def]; cases root_exists "n"
  use select_ax "\k. k * k <= n /\ n < (k + 1) * (k + 1)" "k"
  split >> assumption
qed

theorem fisq_only: !n k. k * k <= n /\ n < (k + 1) * (k + 1) ==> fisq n = k
proof
  intro
  have low "fisq n * fisq n <= n" { note f fisq_root "n"; cases f; assumption }
  have high "n < (fisq n + 1) * (fisq n + 1)" { note f fisq_root "n"; cases f; assumption }
  have a "fisq n <= k" { apply root_once "n" >> assumption }
  have b "k <= fisq n" { apply root_once "n" >> assumption }
  arith
qed
