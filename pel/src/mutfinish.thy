  { have extent "k 0 + sq_at u 0 <= r @SIZE@" { apply duo_extent "r" "h" "v" "t" "u" "k 0"; assumption }
    have base "load 8 m (s + 8) = r @BASE@"
      { have intact "load 8 m (s + 8) = load 8 (duo_mem r h s) (s + 8)" { apply load_same; intro; apply saved >> { { intro; arith } | { apply clear >> arith } } }
        rewrite [intact]; apply duo_origin; assumption }
    use duo_chosen "r" "k" "m" "s" "u"
    exists "v" "t" "u" "k 0"; conjs >> assumption }
