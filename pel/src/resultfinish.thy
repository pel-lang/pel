  { have tag "sq_at u 0 <= 1" { apply duo_tag "r" "h" "v" "u" "k 0"; assumption }
    use duo_chosen "r" "k" "m" "s" "u"
    exists "v" "u" "k 0"; conjs >> { assumption | arith } }
