define meets s2 m2 l2 q k o = (!m b z d e y n h a u w v g t c. world m b z d e y n h a u w v g t c ==> s2 = (text h a u) ==> m2 = number_of h a u w v g ==> l2 = 17008 ==> back m b z d e y n h a u w v g t q k o);

theorem meets_at: !s2 m2 l2 q k o m b z d e y n h a u w v g t c. meets s2 m2 l2 q k o ==> world m b z d e y n h a u w v g t c ==> s2 = (text h a u) ==> m2 = number_of h a u w v g ==> l2 = 17008 ==> back m b z d e y n h a u w v g t q k o
proof intro; unfold_at h1 [meets_def]; apply h1 "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption qed

theorem meets_1: !s2 m2 l2 q k2. closes_at s2 q k2 ==> meets s2 m2 l2 q (SUC k2) Tnil
proof
  intro; unfold [meets_def]; intro
  have b0 "closes_at (text h a u) q k2" { have e1 "s2 = (text h a u)" { assumption }; have e2 "m2 = number_of h a u w v g" { assumption }; have e3 "l2 = 17008" { assumption }; have f1 "(text h a u) = s2" { rewrite [e1] }; have f2 "number_of h a u w v g = m2" { rewrite [e2] }; rewrite [f1]; assumption }
  have e2 "m2 = number_of h a u w v g" { assumption }; apply back_nil "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" "q" "k2" >> assumption
qed

theorem meets_2: !s2 m2 l2 q r k2 o l3. refers is_type s2 q (SUC k2) r ==> meets s2 m2 l2 r 0 o ==> meets s2 m2 l2 q (SUC (SUC k2)) l3 ==> meets s2 m2 l2 q (SUC k2) (Tcons o l3)
proof
  intro; unfold [meets_def]; intro
  have b0 "refers is_type (text h a u) q (SUC k2) r" { have e1 "s2 = (text h a u)" { assumption }; have e2 "m2 = number_of h a u w v g" { assumption }; have e3 "l2 = 17008" { assumption }; have f1 "(text h a u) = s2" { rewrite [e1] }; have f2 "number_of h a u w v g = m2" { rewrite [e2] }; rewrite [f1]; assumption }
  have b1 "back m b z d e y n h a u w v g t r 0 o" { apply meets_at "s2" "m2" "l2" "r" "0" "o" "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }
  have b2 "back m b z d e y n h a u w v g t q (SUC (SUC k2)) l3" { apply meets_at "s2" "m2" "l2" "q" "(SUC (SUC k2))" "l3" "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }
  have e2 "m2 = number_of h a u w v g" { assumption }; apply back_cons "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" "q" "k2" "r" "o" "l3" >> assumption
qed

theorem meets_3: !s2 m2 l2 q p. line_of_kind (Byte 116 (Byte 118 End)) s2 q ==> place 1 s2 q p ==> closes_at s2 q 1 ==> meets s2 m2 l2 q 0 (Tyvar (m2 p))
proof
  intro; unfold [meets_def]; intro
  have b0 "line_of_kind (Byte 116 (Byte 118 End)) (text h a u) q" { have e1 "s2 = (text h a u)" { assumption }; have e2 "m2 = number_of h a u w v g" { assumption }; have e3 "l2 = 17008" { assumption }; have f1 "(text h a u) = s2" { rewrite [e1] }; have f2 "number_of h a u w v g = m2" { rewrite [e2] }; rewrite [f1]; assumption }
  have b1 "place 1 (text h a u) q p" { have e1 "s2 = (text h a u)" { assumption }; have e2 "m2 = number_of h a u w v g" { assumption }; have e3 "l2 = 17008" { assumption }; have f1 "(text h a u) = s2" { rewrite [e1] }; have f2 "number_of h a u w v g = m2" { rewrite [e2] }; rewrite [f1]; assumption }
  have b2 "closes_at (text h a u) q 1" { have e1 "s2 = (text h a u)" { assumption }; have e2 "m2 = number_of h a u w v g" { assumption }; have e3 "l2 = 17008" { assumption }; have f1 "(text h a u) = s2" { rewrite [e1] }; have f2 "number_of h a u w v g = m2" { rewrite [e2] }; rewrite [f1]; assumption }
  have e2 "m2 = number_of h a u w v g" { assumption }; rewrite [e2]; apply back_tv "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" "q" "p" >> assumption
qed

theorem meets_4: !s2 m2 l2 q p. line_of_kind (Byte 116 (Byte 97 End)) s2 q ==> place 1 s2 q p ==> says (Byte 98 (Byte 111 (Byte 111 (Byte 108 End)))) s2 p ==> closes_at s2 q 1 ==> meets s2 m2 l2 q 0 Bool
proof
  intro; unfold [meets_def]; intro
  have b0 "line_of_kind (Byte 116 (Byte 97 End)) (text h a u) q" { have e1 "s2 = (text h a u)" { assumption }; have e2 "m2 = number_of h a u w v g" { assumption }; have e3 "l2 = 17008" { assumption }; have f1 "(text h a u) = s2" { rewrite [e1] }; have f2 "number_of h a u w v g = m2" { rewrite [e2] }; rewrite [f1]; assumption }
  have b1 "place 1 (text h a u) q p" { have e1 "s2 = (text h a u)" { assumption }; have e2 "m2 = number_of h a u w v g" { assumption }; have e3 "l2 = 17008" { assumption }; have f1 "(text h a u) = s2" { rewrite [e1] }; have f2 "number_of h a u w v g = m2" { rewrite [e2] }; rewrite [f1]; assumption }
  have b2 "says (Byte 98 (Byte 111 (Byte 111 (Byte 108 End)))) (text h a u) p" { have e1 "s2 = (text h a u)" { assumption }; have e2 "m2 = number_of h a u w v g" { assumption }; have e3 "l2 = 17008" { assumption }; have f1 "(text h a u) = s2" { rewrite [e1] }; have f2 "number_of h a u w v g = m2" { rewrite [e2] }; rewrite [f1]; assumption }
  have b3 "closes_at (text h a u) q 1" { have e1 "s2 = (text h a u)" { assumption }; have e2 "m2 = number_of h a u w v g" { assumption }; have e3 "l2 = 17008" { assumption }; have f1 "(text h a u) = s2" { rewrite [e1] }; have f2 "number_of h a u w v g = m2" { rewrite [e2] }; rewrite [f1]; assumption }
  have e2 "m2 = number_of h a u w v g" { assumption }; apply back_bool "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" "q" "p" >> assumption
qed

theorem meets_5: !s2 m2 l2 q p. line_of_kind (Byte 116 (Byte 97 End)) s2 q ==> place 1 s2 q p ==> says (Byte 105 (Byte 110 (Byte 100 End))) s2 p ==> closes_at s2 q 1 ==> meets s2 m2 l2 q 0 Ind
proof
  intro; unfold [meets_def]; intro
  have b0 "line_of_kind (Byte 116 (Byte 97 End)) (text h a u) q" { have e1 "s2 = (text h a u)" { assumption }; have e2 "m2 = number_of h a u w v g" { assumption }; have e3 "l2 = 17008" { assumption }; have f1 "(text h a u) = s2" { rewrite [e1] }; have f2 "number_of h a u w v g = m2" { rewrite [e2] }; rewrite [f1]; assumption }
  have b1 "place 1 (text h a u) q p" { have e1 "s2 = (text h a u)" { assumption }; have e2 "m2 = number_of h a u w v g" { assumption }; have e3 "l2 = 17008" { assumption }; have f1 "(text h a u) = s2" { rewrite [e1] }; have f2 "number_of h a u w v g = m2" { rewrite [e2] }; rewrite [f1]; assumption }
  have b2 "says (Byte 105 (Byte 110 (Byte 100 End))) (text h a u) p" { have e1 "s2 = (text h a u)" { assumption }; have e2 "m2 = number_of h a u w v g" { assumption }; have e3 "l2 = 17008" { assumption }; have f1 "(text h a u) = s2" { rewrite [e1] }; have f2 "number_of h a u w v g = m2" { rewrite [e2] }; rewrite [f1]; assumption }
  have b3 "closes_at (text h a u) q 1" { have e1 "s2 = (text h a u)" { assumption }; have e2 "m2 = number_of h a u w v g" { assumption }; have e3 "l2 = 17008" { assumption }; have f1 "(text h a u) = s2" { rewrite [e1] }; have f2 "number_of h a u w v g = m2" { rewrite [e2] }; rewrite [f1]; assumption }
  have e2 "m2 = number_of h a u w v g" { assumption }; apply back_ind "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" "q" "p" >> assumption
qed

theorem meets_6: !s2 m2 l2 q r r2 p o o2. line_of_kind (Byte 116 (Byte 97 End)) s2 q ==> place 1 s2 q p ==> says (Byte 102 (Byte 117 (Byte 110 End))) s2 p ==> closes_at s2 q 3 ==> refers is_type s2 q 2 r ==> refers is_type s2 q 3 r2 ==> meets s2 m2 l2 r 0 o ==> meets s2 m2 l2 r2 0 o2 ==> meets s2 m2 l2 q 0 (Arrow o o2)
proof
  intro; unfold [meets_def]; intro
  have b0 "line_of_kind (Byte 116 (Byte 97 End)) (text h a u) q" { have e1 "s2 = (text h a u)" { assumption }; have e2 "m2 = number_of h a u w v g" { assumption }; have e3 "l2 = 17008" { assumption }; have f1 "(text h a u) = s2" { rewrite [e1] }; have f2 "number_of h a u w v g = m2" { rewrite [e2] }; rewrite [f1]; assumption }
  have b1 "place 1 (text h a u) q p" { have e1 "s2 = (text h a u)" { assumption }; have e2 "m2 = number_of h a u w v g" { assumption }; have e3 "l2 = 17008" { assumption }; have f1 "(text h a u) = s2" { rewrite [e1] }; have f2 "number_of h a u w v g = m2" { rewrite [e2] }; rewrite [f1]; assumption }
  have b2 "says (Byte 102 (Byte 117 (Byte 110 End))) (text h a u) p" { have e1 "s2 = (text h a u)" { assumption }; have e2 "m2 = number_of h a u w v g" { assumption }; have e3 "l2 = 17008" { assumption }; have f1 "(text h a u) = s2" { rewrite [e1] }; have f2 "number_of h a u w v g = m2" { rewrite [e2] }; rewrite [f1]; assumption }
  have b3 "closes_at (text h a u) q 3" { have e1 "s2 = (text h a u)" { assumption }; have e2 "m2 = number_of h a u w v g" { assumption }; have e3 "l2 = 17008" { assumption }; have f1 "(text h a u) = s2" { rewrite [e1] }; have f2 "number_of h a u w v g = m2" { rewrite [e2] }; rewrite [f1]; assumption }
  have b4 "refers is_type (text h a u) q 2 r" { have e1 "s2 = (text h a u)" { assumption }; have e2 "m2 = number_of h a u w v g" { assumption }; have e3 "l2 = 17008" { assumption }; have f1 "(text h a u) = s2" { rewrite [e1] }; have f2 "number_of h a u w v g = m2" { rewrite [e2] }; rewrite [f1]; assumption }
  have b5 "refers is_type (text h a u) q 3 r2" { have e1 "s2 = (text h a u)" { assumption }; have e2 "m2 = number_of h a u w v g" { assumption }; have e3 "l2 = 17008" { assumption }; have f1 "(text h a u) = s2" { rewrite [e1] }; have f2 "number_of h a u w v g = m2" { rewrite [e2] }; rewrite [f1]; assumption }
  have b6 "back m b z d e y n h a u w v g t r 0 o" { apply meets_at "s2" "m2" "l2" "r" "0" "o" "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }
  have b7 "back m b z d e y n h a u w v g t r2 0 o2" { apply meets_at "s2" "m2" "l2" "r2" "0" "o2" "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }
  have e2 "m2 = number_of h a u w v g" { assumption }; apply back_fun "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" "q" "p" "r" "r2" "o" "o2" >> assumption
qed

theorem meets_7: !s2 m2 l2 q r o3 l3. line_of_kind (Byte 116 (Byte 97 End)) s2 q ==> line_of_kind (Byte 100 (Byte 101 (Byte 102 (Byte 116 (Byte 121 (Byte 112 (Byte 101 End))))))) s2 r ==> r < q ==> named_by s2 q 1 r 1 ==> meets s2 m2 l2 r 0 o3 ==> meets s2 m2 l2 q 2 l3 ==> meets s2 m2 l2 q 0 (Tyapp o3 l3)
proof
  intro; unfold [meets_def]; intro
  have b0 "line_of_kind (Byte 116 (Byte 97 End)) (text h a u) q" { have e1 "s2 = (text h a u)" { assumption }; have e2 "m2 = number_of h a u w v g" { assumption }; have e3 "l2 = 17008" { assumption }; have f1 "(text h a u) = s2" { rewrite [e1] }; have f2 "number_of h a u w v g = m2" { rewrite [e2] }; rewrite [f1]; assumption }
  have b1 "line_of_kind (Byte 100 (Byte 101 (Byte 102 (Byte 116 (Byte 121 (Byte 112 (Byte 101 End))))))) (text h a u) r" { have e1 "s2 = (text h a u)" { assumption }; have e2 "m2 = number_of h a u w v g" { assumption }; have e3 "l2 = 17008" { assumption }; have f1 "(text h a u) = s2" { rewrite [e1] }; have f2 "number_of h a u w v g = m2" { rewrite [e2] }; rewrite [f1]; assumption }
  have b3 "named_by (text h a u) q 1 r 1" { have e1 "s2 = (text h a u)" { assumption }; have e2 "m2 = number_of h a u w v g" { assumption }; have e3 "l2 = 17008" { assumption }; have f1 "(text h a u) = s2" { rewrite [e1] }; have f2 "number_of h a u w v g = m2" { rewrite [e2] }; rewrite [f1]; assumption }
  have b4 "back m b z d e y n h a u w v g t r 0 o3" { apply meets_at "s2" "m2" "l2" "r" "0" "o3" "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }
  have b5 "back m b z d e y n h a u w v g t q 2 l3" { apply meets_at "s2" "m2" "l2" "q" "2" "l3" "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }
  have e2 "m2 = number_of h a u w v g" { assumption }; apply back_new "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" "q" "r" "o3" "l3" >> assumption
qed

theorem meets_8: !s2 m2 l2 q r p o o4 v2. line_of_kind (Byte 100 (Byte 101 (Byte 102 (Byte 116 (Byte 121 (Byte 112 (Byte 101 End))))))) s2 q ==> place 1 s2 q p ==> refers is_term s2 q 5 r ==> meets s2 m2 l2 r 0 (Comb o4 o) ==> parameters s2 m2 o4 v2 ==> closes_at s2 q 5 ==> meets s2 m2 l2 q 0 (Made (m2 p) (Comb o4 o) v2)
proof
  intro; unfold [meets_def]; intro
  have b0 "line_of_kind (Byte 100 (Byte 101 (Byte 102 (Byte 116 (Byte 121 (Byte 112 (Byte 101 End))))))) (text h a u) q" { have e1 "s2 = (text h a u)" { assumption }; have e2 "m2 = number_of h a u w v g" { assumption }; have e3 "l2 = 17008" { assumption }; have f1 "(text h a u) = s2" { rewrite [e1] }; have f2 "number_of h a u w v g = m2" { rewrite [e2] }; rewrite [f1]; assumption }
  have b1 "place 1 (text h a u) q p" { have e1 "s2 = (text h a u)" { assumption }; have e2 "m2 = number_of h a u w v g" { assumption }; have e3 "l2 = 17008" { assumption }; have f1 "(text h a u) = s2" { rewrite [e1] }; have f2 "number_of h a u w v g = m2" { rewrite [e2] }; rewrite [f1]; assumption }
  have b2 "refers is_term (text h a u) q 5 r" { have e1 "s2 = (text h a u)" { assumption }; have e2 "m2 = number_of h a u w v g" { assumption }; have e3 "l2 = 17008" { assumption }; have f1 "(text h a u) = s2" { rewrite [e1] }; have f2 "number_of h a u w v g = m2" { rewrite [e2] }; rewrite [f1]; assumption }
  have b3 "back m b z d e y n h a u w v g t r 0 (Comb o4 o)" { apply meets_at "s2" "m2" "l2" "r" "0" "(Comb o4 o)" "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }
  have b4 "parameters (text h a u) (number_of h a u w v g) o4 v2" { have e1 "s2 = (text h a u)" { assumption }; have e2 "m2 = number_of h a u w v g" { assumption }; have e3 "l2 = 17008" { assumption }; have f1 "(text h a u) = s2" { rewrite [e1] }; have f2 "number_of h a u w v g = m2" { rewrite [e2] }; rewrite [f1, f2]; assumption }
  have b5 "closes_at (text h a u) q 5" { have e1 "s2 = (text h a u)" { assumption }; have e2 "m2 = number_of h a u w v g" { assumption }; have e3 "l2 = 17008" { assumption }; have f1 "(text h a u) = s2" { rewrite [e1] }; have f2 "number_of h a u w v g = m2" { rewrite [e2] }; rewrite [f1]; assumption }
  have e2 "m2 = number_of h a u w v g" { assumption }; rewrite [e2]; apply back_deftype "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" "q" "p" "r" "o4" "o" "v2" >> assumption
qed

theorem meets_9: !s2 m2 l2 q r p o3. line_of_kind (Byte 118 End) s2 q ==> place 1 s2 q p ==> refers is_type s2 q 2 r ==> meets s2 m2 l2 r 0 o3 ==> closes_at s2 q 2 ==> meets s2 m2 l2 q 0 (Free (m2 p) o3)
proof
  intro; unfold [meets_def]; intro
  have b0 "line_of_kind (Byte 118 End) (text h a u) q" { have e1 "s2 = (text h a u)" { assumption }; have e2 "m2 = number_of h a u w v g" { assumption }; have e3 "l2 = 17008" { assumption }; have f1 "(text h a u) = s2" { rewrite [e1] }; have f2 "number_of h a u w v g = m2" { rewrite [e2] }; rewrite [f1]; assumption }
  have b1 "place 1 (text h a u) q p" { have e1 "s2 = (text h a u)" { assumption }; have e2 "m2 = number_of h a u w v g" { assumption }; have e3 "l2 = 17008" { assumption }; have f1 "(text h a u) = s2" { rewrite [e1] }; have f2 "number_of h a u w v g = m2" { rewrite [e2] }; rewrite [f1]; assumption }
  have b2 "refers is_type (text h a u) q 2 r" { have e1 "s2 = (text h a u)" { assumption }; have e2 "m2 = number_of h a u w v g" { assumption }; have e3 "l2 = 17008" { assumption }; have f1 "(text h a u) = s2" { rewrite [e1] }; have f2 "number_of h a u w v g = m2" { rewrite [e2] }; rewrite [f1]; assumption }
  have b3 "back m b z d e y n h a u w v g t r 0 o3" { apply meets_at "s2" "m2" "l2" "r" "0" "o3" "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }
  have b4 "closes_at (text h a u) q 2" { have e1 "s2 = (text h a u)" { assumption }; have e2 "m2 = number_of h a u w v g" { assumption }; have e3 "l2 = 17008" { assumption }; have f1 "(text h a u) = s2" { rewrite [e1] }; have f2 "number_of h a u w v g = m2" { rewrite [e2] }; rewrite [f1]; assumption }
  have e2 "m2 = number_of h a u w v g" { assumption }; rewrite [e2]; apply back_v "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" "q" "p" "r" "o3" >> assumption
qed

theorem meets_10: !s2 m2 l2 q r i2 o3. line_of_kind (Byte 98 End) s2 q ==> number_at s2 q 1 i2 ==> refers is_type s2 q 2 r ==> meets s2 m2 l2 r 0 o3 ==> closes_at s2 q 2 ==> meets s2 m2 l2 q 0 (Bound i2 o3)
proof
  intro; unfold [meets_def]; intro
  have b0 "line_of_kind (Byte 98 End) (text h a u) q" { have e1 "s2 = (text h a u)" { assumption }; have e2 "m2 = number_of h a u w v g" { assumption }; have e3 "l2 = 17008" { assumption }; have f1 "(text h a u) = s2" { rewrite [e1] }; have f2 "number_of h a u w v g = m2" { rewrite [e2] }; rewrite [f1]; assumption }
  have b1 "number_at (text h a u) q 1 i2" { have e1 "s2 = (text h a u)" { assumption }; have e2 "m2 = number_of h a u w v g" { assumption }; have e3 "l2 = 17008" { assumption }; have f1 "(text h a u) = s2" { rewrite [e1] }; have f2 "number_of h a u w v g = m2" { rewrite [e2] }; rewrite [f1]; assumption }
  have b2 "refers is_type (text h a u) q 2 r" { have e1 "s2 = (text h a u)" { assumption }; have e2 "m2 = number_of h a u w v g" { assumption }; have e3 "l2 = 17008" { assumption }; have f1 "(text h a u) = s2" { rewrite [e1] }; have f2 "number_of h a u w v g = m2" { rewrite [e2] }; rewrite [f1]; assumption }
  have b3 "back m b z d e y n h a u w v g t r 0 o3" { apply meets_at "s2" "m2" "l2" "r" "0" "o3" "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }
  have b4 "closes_at (text h a u) q 2" { have e1 "s2 = (text h a u)" { assumption }; have e2 "m2 = number_of h a u w v g" { assumption }; have e3 "l2 = 17008" { assumption }; have f1 "(text h a u) = s2" { rewrite [e1] }; have f2 "number_of h a u w v g = m2" { rewrite [e2] }; rewrite [f1]; assumption }
  have e2 "m2 = number_of h a u w v g" { assumption }; apply back_b "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" "q" "r" "o3" "i2" >> assumption
qed

theorem meets_11: !s2 m2 l2 q r r2 o o4. line_of_kind (Byte 97 End) s2 q ==> refers is_term s2 q 1 r ==> refers is_term s2 q 2 r2 ==> meets s2 m2 l2 r 0 o4 ==> meets s2 m2 l2 r2 0 o ==> closes_at s2 q 2 ==> meets s2 m2 l2 q 0 (Comb o4 o)
proof
  intro; unfold [meets_def]; intro
  have b0 "line_of_kind (Byte 97 End) (text h a u) q" { have e1 "s2 = (text h a u)" { assumption }; have e2 "m2 = number_of h a u w v g" { assumption }; have e3 "l2 = 17008" { assumption }; have f1 "(text h a u) = s2" { rewrite [e1] }; have f2 "number_of h a u w v g = m2" { rewrite [e2] }; rewrite [f1]; assumption }
  have b1 "refers is_term (text h a u) q 1 r" { have e1 "s2 = (text h a u)" { assumption }; have e2 "m2 = number_of h a u w v g" { assumption }; have e3 "l2 = 17008" { assumption }; have f1 "(text h a u) = s2" { rewrite [e1] }; have f2 "number_of h a u w v g = m2" { rewrite [e2] }; rewrite [f1]; assumption }
  have b2 "refers is_term (text h a u) q 2 r2" { have e1 "s2 = (text h a u)" { assumption }; have e2 "m2 = number_of h a u w v g" { assumption }; have e3 "l2 = 17008" { assumption }; have f1 "(text h a u) = s2" { rewrite [e1] }; have f2 "number_of h a u w v g = m2" { rewrite [e2] }; rewrite [f1]; assumption }
  have b3 "back m b z d e y n h a u w v g t r 0 o4" { apply meets_at "s2" "m2" "l2" "r" "0" "o4" "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }
  have b4 "back m b z d e y n h a u w v g t r2 0 o" { apply meets_at "s2" "m2" "l2" "r2" "0" "o" "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }
  have b5 "closes_at (text h a u) q 2" { have e1 "s2 = (text h a u)" { assumption }; have e2 "m2 = number_of h a u w v g" { assumption }; have e3 "l2 = 17008" { assumption }; have f1 "(text h a u) = s2" { rewrite [e1] }; have f2 "number_of h a u w v g = m2" { rewrite [e2] }; rewrite [f1]; assumption }
  have e2 "m2 = number_of h a u w v g" { assumption }; apply back_a "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" "q" "r" "o4" "r2" "o" >> assumption
qed

theorem meets_12: !s2 m2 l2 q r r2 o o2 o4. line_of_kind (Byte 108 End) s2 q ==> refers is_type s2 q 1 r ==> refers is_term s2 q 2 r2 ==> meets s2 m2 l2 r 0 (Arrow o o2) ==> meets s2 m2 l2 r2 0 o4 ==> typeof o4 = o2 ==> closes_at s2 q 2 ==> meets s2 m2 l2 q 0 (Lam o o4)
proof
  intro; unfold [meets_def]; intro
  have b0 "line_of_kind (Byte 108 End) (text h a u) q" { have e1 "s2 = (text h a u)" { assumption }; have e2 "m2 = number_of h a u w v g" { assumption }; have e3 "l2 = 17008" { assumption }; have f1 "(text h a u) = s2" { rewrite [e1] }; have f2 "number_of h a u w v g = m2" { rewrite [e2] }; rewrite [f1]; assumption }
  have b1 "refers is_type (text h a u) q 1 r" { have e1 "s2 = (text h a u)" { assumption }; have e2 "m2 = number_of h a u w v g" { assumption }; have e3 "l2 = 17008" { assumption }; have f1 "(text h a u) = s2" { rewrite [e1] }; have f2 "number_of h a u w v g = m2" { rewrite [e2] }; rewrite [f1]; assumption }
  have b2 "refers is_term (text h a u) q 2 r2" { have e1 "s2 = (text h a u)" { assumption }; have e2 "m2 = number_of h a u w v g" { assumption }; have e3 "l2 = 17008" { assumption }; have f1 "(text h a u) = s2" { rewrite [e1] }; have f2 "number_of h a u w v g = m2" { rewrite [e2] }; rewrite [f1]; assumption }
  have b3 "back m b z d e y n h a u w v g t r 0 (Arrow o o2)" { apply meets_at "s2" "m2" "l2" "r" "0" "(Arrow o o2)" "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }
  have b4 "back m b z d e y n h a u w v g t r2 0 o4" { apply meets_at "s2" "m2" "l2" "r2" "0" "o4" "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }
  have b6 "closes_at (text h a u) q 2" { have e1 "s2 = (text h a u)" { assumption }; have e2 "m2 = number_of h a u w v g" { assumption }; have e3 "l2 = 17008" { assumption }; have f1 "(text h a u) = s2" { rewrite [e1] }; have f2 "number_of h a u w v g = m2" { rewrite [e2] }; rewrite [f1]; assumption }
  have e2 "m2 = number_of h a u w v g" { assumption }; apply back_l "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" "q" "r" "o" "o2" "r2" "o4" >> assumption
qed

theorem meets_13: !s2 m2 l2 q r p o3. line_of_kind (Byte 99 End) s2 q ==> place 1 s2 q p ==> says (Byte 61 End) s2 p ==> refers is_type s2 q 2 r ==> meets s2 m2 l2 r 0 o3 ==> closes_at s2 q 2 ==> meets s2 m2 l2 q 0 (Con 0 (Prim 0) o3)
proof
  intro; unfold [meets_def]; intro
  have b0 "line_of_kind (Byte 99 End) (text h a u) q" { have e1 "s2 = (text h a u)" { assumption }; have e2 "m2 = number_of h a u w v g" { assumption }; have e3 "l2 = 17008" { assumption }; have f1 "(text h a u) = s2" { rewrite [e1] }; have f2 "number_of h a u w v g = m2" { rewrite [e2] }; rewrite [f1]; assumption }
  have b1 "place 1 (text h a u) q p" { have e1 "s2 = (text h a u)" { assumption }; have e2 "m2 = number_of h a u w v g" { assumption }; have e3 "l2 = 17008" { assumption }; have f1 "(text h a u) = s2" { rewrite [e1] }; have f2 "number_of h a u w v g = m2" { rewrite [e2] }; rewrite [f1]; assumption }
  have b2 "says (Byte 61 End) (text h a u) p" { have e1 "s2 = (text h a u)" { assumption }; have e2 "m2 = number_of h a u w v g" { assumption }; have e3 "l2 = 17008" { assumption }; have f1 "(text h a u) = s2" { rewrite [e1] }; have f2 "number_of h a u w v g = m2" { rewrite [e2] }; rewrite [f1]; assumption }
  have b3 "refers is_type (text h a u) q 2 r" { have e1 "s2 = (text h a u)" { assumption }; have e2 "m2 = number_of h a u w v g" { assumption }; have e3 "l2 = 17008" { assumption }; have f1 "(text h a u) = s2" { rewrite [e1] }; have f2 "number_of h a u w v g = m2" { rewrite [e2] }; rewrite [f1]; assumption }
  have b4 "back m b z d e y n h a u w v g t r 0 o3" { apply meets_at "s2" "m2" "l2" "r" "0" "o3" "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }
  have b5 "closes_at (text h a u) q 2" { have e1 "s2 = (text h a u)" { assumption }; have e2 "m2 = number_of h a u w v g" { assumption }; have e3 "l2 = 17008" { assumption }; have f1 "(text h a u) = s2" { rewrite [e1] }; have f2 "number_of h a u w v g = m2" { rewrite [e2] }; rewrite [f1]; assumption }
  have e2 "m2 = number_of h a u w v g" { assumption }; apply back_c_eq "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" "q" "p" "r" "o3" >> assumption
qed

theorem meets_14: !s2 m2 l2 q r p o3. line_of_kind (Byte 99 End) s2 q ==> place 1 s2 q p ==> says (Byte 64 End) s2 p ==> refers is_type s2 q 2 r ==> meets s2 m2 l2 r 0 o3 ==> closes_at s2 q 2 ==> meets s2 m2 l2 q 0 (Con 0 (Prim 1) o3)
proof
  intro; unfold [meets_def]; intro
  have b0 "line_of_kind (Byte 99 End) (text h a u) q" { have e1 "s2 = (text h a u)" { assumption }; have e2 "m2 = number_of h a u w v g" { assumption }; have e3 "l2 = 17008" { assumption }; have f1 "(text h a u) = s2" { rewrite [e1] }; have f2 "number_of h a u w v g = m2" { rewrite [e2] }; rewrite [f1]; assumption }
  have b1 "place 1 (text h a u) q p" { have e1 "s2 = (text h a u)" { assumption }; have e2 "m2 = number_of h a u w v g" { assumption }; have e3 "l2 = 17008" { assumption }; have f1 "(text h a u) = s2" { rewrite [e1] }; have f2 "number_of h a u w v g = m2" { rewrite [e2] }; rewrite [f1]; assumption }
  have b2 "says (Byte 64 End) (text h a u) p" { have e1 "s2 = (text h a u)" { assumption }; have e2 "m2 = number_of h a u w v g" { assumption }; have e3 "l2 = 17008" { assumption }; have f1 "(text h a u) = s2" { rewrite [e1] }; have f2 "number_of h a u w v g = m2" { rewrite [e2] }; rewrite [f1]; assumption }
  have b3 "refers is_type (text h a u) q 2 r" { have e1 "s2 = (text h a u)" { assumption }; have e2 "m2 = number_of h a u w v g" { assumption }; have e3 "l2 = 17008" { assumption }; have f1 "(text h a u) = s2" { rewrite [e1] }; have f2 "number_of h a u w v g = m2" { rewrite [e2] }; rewrite [f1]; assumption }
  have b4 "back m b z d e y n h a u w v g t r 0 o3" { apply meets_at "s2" "m2" "l2" "r" "0" "o3" "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }
  have b5 "closes_at (text h a u) q 2" { have e1 "s2 = (text h a u)" { assumption }; have e2 "m2 = number_of h a u w v g" { assumption }; have e3 "l2 = 17008" { assumption }; have f1 "(text h a u) = s2" { rewrite [e1] }; have f2 "number_of h a u w v g = m2" { rewrite [e2] }; rewrite [f1]; assumption }
  have e2 "m2 = number_of h a u w v g" { assumption }; apply back_c_at "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" "q" "p" "r" "o3" >> assumption
qed

theorem meets_15: !s2 m2 l2 q r p o3. q < l2 ==> line_of_kind (Byte 99 End) s2 q ==> place 1 s2 q p ==> says (Byte 37 (Byte 83 End)) s2 p ==> refers is_type s2 q 2 r ==> meets s2 m2 l2 r 0 o3 ==> closes_at s2 q 2 ==> meets s2 m2 l2 q 0 (Con 0 (Prim 2) o3)
proof
  intro; unfold [meets_def]; intro
  have b0 "q < 17008" { have e1 "s2 = (text h a u)" { assumption }; have e2 "m2 = number_of h a u w v g" { assumption }; have e3 "l2 = 17008" { assumption }; have f1 "(text h a u) = s2" { rewrite [e1] }; have f2 "number_of h a u w v g = m2" { rewrite [e2] }; arith }
  have b1 "line_of_kind (Byte 99 End) (text h a u) q" { have e1 "s2 = (text h a u)" { assumption }; have e2 "m2 = number_of h a u w v g" { assumption }; have e3 "l2 = 17008" { assumption }; have f1 "(text h a u) = s2" { rewrite [e1] }; have f2 "number_of h a u w v g = m2" { rewrite [e2] }; rewrite [f1]; assumption }
  have b2 "place 1 (text h a u) q p" { have e1 "s2 = (text h a u)" { assumption }; have e2 "m2 = number_of h a u w v g" { assumption }; have e3 "l2 = 17008" { assumption }; have f1 "(text h a u) = s2" { rewrite [e1] }; have f2 "number_of h a u w v g = m2" { rewrite [e2] }; rewrite [f1]; assumption }
  have b3 "says (Byte 37 (Byte 83 End)) (text h a u) p" { have e1 "s2 = (text h a u)" { assumption }; have e2 "m2 = number_of h a u w v g" { assumption }; have e3 "l2 = 17008" { assumption }; have f1 "(text h a u) = s2" { rewrite [e1] }; have f2 "number_of h a u w v g = m2" { rewrite [e2] }; rewrite [f1]; assumption }
  have b4 "refers is_type (text h a u) q 2 r" { have e1 "s2 = (text h a u)" { assumption }; have e2 "m2 = number_of h a u w v g" { assumption }; have e3 "l2 = 17008" { assumption }; have f1 "(text h a u) = s2" { rewrite [e1] }; have f2 "number_of h a u w v g = m2" { rewrite [e2] }; rewrite [f1]; assumption }
  have b5 "back m b z d e y n h a u w v g t r 0 o3" { apply meets_at "s2" "m2" "l2" "r" "0" "o3" "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }
  have b6 "closes_at (text h a u) q 2" { have e1 "s2 = (text h a u)" { assumption }; have e2 "m2 = number_of h a u w v g" { assumption }; have e3 "l2 = 17008" { assumption }; have f1 "(text h a u) = s2" { rewrite [e1] }; have f2 "number_of h a u w v g = m2" { rewrite [e2] }; rewrite [f1]; assumption }
  have e2 "m2 = number_of h a u w v g" { assumption }; apply back_c_pair "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" "q" "p" "r" "o3" >> assumption
qed

theorem meets_16: !s2 m2 l2 q r p o3. q < l2 ==> line_of_kind (Byte 99 End) s2 q ==> place 1 s2 q p ==> says (Byte 37 (Byte 90 End)) s2 p ==> refers is_type s2 q 2 r ==> meets s2 m2 l2 r 0 o3 ==> closes_at s2 q 2 ==> meets s2 m2 l2 q 0 (Con 0 (Prim 3) o3)
proof
  intro; unfold [meets_def]; intro
  have b0 "q < 17008" { have e1 "s2 = (text h a u)" { assumption }; have e2 "m2 = number_of h a u w v g" { assumption }; have e3 "l2 = 17008" { assumption }; have f1 "(text h a u) = s2" { rewrite [e1] }; have f2 "number_of h a u w v g = m2" { rewrite [e2] }; arith }
  have b1 "line_of_kind (Byte 99 End) (text h a u) q" { have e1 "s2 = (text h a u)" { assumption }; have e2 "m2 = number_of h a u w v g" { assumption }; have e3 "l2 = 17008" { assumption }; have f1 "(text h a u) = s2" { rewrite [e1] }; have f2 "number_of h a u w v g = m2" { rewrite [e2] }; rewrite [f1]; assumption }
  have b2 "place 1 (text h a u) q p" { have e1 "s2 = (text h a u)" { assumption }; have e2 "m2 = number_of h a u w v g" { assumption }; have e3 "l2 = 17008" { assumption }; have f1 "(text h a u) = s2" { rewrite [e1] }; have f2 "number_of h a u w v g = m2" { rewrite [e2] }; rewrite [f1]; assumption }
  have b3 "says (Byte 37 (Byte 90 End)) (text h a u) p" { have e1 "s2 = (text h a u)" { assumption }; have e2 "m2 = number_of h a u w v g" { assumption }; have e3 "l2 = 17008" { assumption }; have f1 "(text h a u) = s2" { rewrite [e1] }; have f2 "number_of h a u w v g = m2" { rewrite [e2] }; rewrite [f1]; assumption }
  have b4 "refers is_type (text h a u) q 2 r" { have e1 "s2 = (text h a u)" { assumption }; have e2 "m2 = number_of h a u w v g" { assumption }; have e3 "l2 = 17008" { assumption }; have f1 "(text h a u) = s2" { rewrite [e1] }; have f2 "number_of h a u w v g = m2" { rewrite [e2] }; rewrite [f1]; assumption }
  have b5 "back m b z d e y n h a u w v g t r 0 o3" { apply meets_at "s2" "m2" "l2" "r" "0" "o3" "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }
  have b6 "closes_at (text h a u) q 2" { have e1 "s2 = (text h a u)" { assumption }; have e2 "m2 = number_of h a u w v g" { assumption }; have e3 "l2 = 17008" { assumption }; have f1 "(text h a u) = s2" { rewrite [e1] }; have f2 "number_of h a u w v g = m2" { rewrite [e2] }; rewrite [f1]; assumption }
  have e2 "m2 = number_of h a u w v g" { assumption }; apply back_c_none "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" "q" "p" "r" "o3" >> assumption
qed

theorem meets_17: !s2 m2 l2 q r r2 r3 o4 o3. line_of_kind (Byte 99 End) s2 q ==> line_of_kind (Byte 100 (Byte 101 (Byte 102 (Byte 105 (Byte 110 (Byte 101 End)))))) s2 r ==> r < q ==> named_by s2 q 1 r 1 ==> closes_at s2 r 2 ==> refers is_term s2 r 2 r2 ==> meets s2 m2 l2 r2 0 o4 ==> refers is_type s2 q 2 r3 ==> meets s2 m2 l2 r3 0 o3 ==> closes_at s2 q 2 ==> meets s2 m2 l2 q 0 (Con 1 o4 o3)
proof
  intro; unfold [meets_def]; intro
  have b0 "line_of_kind (Byte 99 End) (text h a u) q" { have e1 "s2 = (text h a u)" { assumption }; have e2 "m2 = number_of h a u w v g" { assumption }; have e3 "l2 = 17008" { assumption }; have f1 "(text h a u) = s2" { rewrite [e1] }; have f2 "number_of h a u w v g = m2" { rewrite [e2] }; rewrite [f1]; assumption }
  have b1 "line_of_kind (Byte 100 (Byte 101 (Byte 102 (Byte 105 (Byte 110 (Byte 101 End)))))) (text h a u) r" { have e1 "s2 = (text h a u)" { assumption }; have e2 "m2 = number_of h a u w v g" { assumption }; have e3 "l2 = 17008" { assumption }; have f1 "(text h a u) = s2" { rewrite [e1] }; have f2 "number_of h a u w v g = m2" { rewrite [e2] }; rewrite [f1]; assumption }
  have b3 "named_by (text h a u) q 1 r 1" { have e1 "s2 = (text h a u)" { assumption }; have e2 "m2 = number_of h a u w v g" { assumption }; have e3 "l2 = 17008" { assumption }; have f1 "(text h a u) = s2" { rewrite [e1] }; have f2 "number_of h a u w v g = m2" { rewrite [e2] }; rewrite [f1]; assumption }
  have b4 "closes_at (text h a u) r 2" { have e1 "s2 = (text h a u)" { assumption }; have e2 "m2 = number_of h a u w v g" { assumption }; have e3 "l2 = 17008" { assumption }; have f1 "(text h a u) = s2" { rewrite [e1] }; have f2 "number_of h a u w v g = m2" { rewrite [e2] }; rewrite [f1]; assumption }
  have b5 "refers is_term (text h a u) r 2 r2" { have e1 "s2 = (text h a u)" { assumption }; have e2 "m2 = number_of h a u w v g" { assumption }; have e3 "l2 = 17008" { assumption }; have f1 "(text h a u) = s2" { rewrite [e1] }; have f2 "number_of h a u w v g = m2" { rewrite [e2] }; rewrite [f1]; assumption }
  have b6 "back m b z d e y n h a u w v g t r2 0 o4" { apply meets_at "s2" "m2" "l2" "r2" "0" "o4" "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }
  have b7 "refers is_type (text h a u) q 2 r3" { have e1 "s2 = (text h a u)" { assumption }; have e2 "m2 = number_of h a u w v g" { assumption }; have e3 "l2 = 17008" { assumption }; have f1 "(text h a u) = s2" { rewrite [e1] }; have f2 "number_of h a u w v g = m2" { rewrite [e2] }; rewrite [f1]; assumption }
  have b8 "back m b z d e y n h a u w v g t r3 0 o3" { apply meets_at "s2" "m2" "l2" "r3" "0" "o3" "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }
  have b9 "closes_at (text h a u) q 2" { have e1 "s2 = (text h a u)" { assumption }; have e2 "m2 = number_of h a u w v g" { assumption }; have e3 "l2 = 17008" { assumption }; have f1 "(text h a u) = s2" { rewrite [e1] }; have f2 "number_of h a u w v g = m2" { rewrite [e2] }; rewrite [f1]; assumption }
  have e2 "m2 = number_of h a u w v g" { assumption }; apply back_c_def "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" "q" "r" "r2" "r3" "o3" "o4" >> assumption
qed

theorem meets_18: !s2 m2 l2 q r r3 o4 o3. line_of_kind (Byte 99 End) s2 q ==> line_of_kind (Byte 100 (Byte 101 (Byte 102 (Byte 116 (Byte 121 (Byte 112 (Byte 101 End))))))) s2 r ==> r < q ==> named_by s2 q 1 r 2 ==> meets s2 m2 l2 r 0 o4 ==> refers is_type s2 q 2 r3 ==> meets s2 m2 l2 r3 0 o3 ==> closes_at s2 q 2 ==> meets s2 m2 l2 q 0 (Con 2 o4 o3)
proof
  intro; unfold [meets_def]; intro
  have b0 "line_of_kind (Byte 99 End) (text h a u) q" { have e1 "s2 = (text h a u)" { assumption }; have e2 "m2 = number_of h a u w v g" { assumption }; have e3 "l2 = 17008" { assumption }; have f1 "(text h a u) = s2" { rewrite [e1] }; have f2 "number_of h a u w v g = m2" { rewrite [e2] }; rewrite [f1]; assumption }
  have b1 "line_of_kind (Byte 100 (Byte 101 (Byte 102 (Byte 116 (Byte 121 (Byte 112 (Byte 101 End))))))) (text h a u) r" { have e1 "s2 = (text h a u)" { assumption }; have e2 "m2 = number_of h a u w v g" { assumption }; have e3 "l2 = 17008" { assumption }; have f1 "(text h a u) = s2" { rewrite [e1] }; have f2 "number_of h a u w v g = m2" { rewrite [e2] }; rewrite [f1]; assumption }
  have b3 "named_by (text h a u) q 1 r 2" { have e1 "s2 = (text h a u)" { assumption }; have e2 "m2 = number_of h a u w v g" { assumption }; have e3 "l2 = 17008" { assumption }; have f1 "(text h a u) = s2" { rewrite [e1] }; have f2 "number_of h a u w v g = m2" { rewrite [e2] }; rewrite [f1]; assumption }
  have b4 "back m b z d e y n h a u w v g t r 0 o4" { apply meets_at "s2" "m2" "l2" "r" "0" "o4" "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }
  have b5 "refers is_type (text h a u) q 2 r3" { have e1 "s2 = (text h a u)" { assumption }; have e2 "m2 = number_of h a u w v g" { assumption }; have e3 "l2 = 17008" { assumption }; have f1 "(text h a u) = s2" { rewrite [e1] }; have f2 "number_of h a u w v g = m2" { rewrite [e2] }; rewrite [f1]; assumption }
  have b6 "back m b z d e y n h a u w v g t r3 0 o3" { apply meets_at "s2" "m2" "l2" "r3" "0" "o3" "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }
  have b7 "closes_at (text h a u) q 2" { have e1 "s2 = (text h a u)" { assumption }; have e2 "m2 = number_of h a u w v g" { assumption }; have e3 "l2 = 17008" { assumption }; have f1 "(text h a u) = s2" { rewrite [e1] }; have f2 "number_of h a u w v g = m2" { rewrite [e2] }; rewrite [f1]; assumption }
  have e2 "m2 = number_of h a u w v g" { assumption }; apply back_c_def2 "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" "q" "r" "r3" "o3" "o4" >> assumption
qed

theorem meets_19: !s2 m2 l2 q r r3 o4 o3. line_of_kind (Byte 99 End) s2 q ==> line_of_kind (Byte 100 (Byte 101 (Byte 102 (Byte 116 (Byte 121 (Byte 112 (Byte 101 End))))))) s2 r ==> r < q ==> named_by s2 q 1 r 3 ==> meets s2 m2 l2 r 0 o4 ==> refers is_type s2 q 2 r3 ==> meets s2 m2 l2 r3 0 o3 ==> closes_at s2 q 2 ==> meets s2 m2 l2 q 0 (Con 3 o4 o3)
proof
  intro; unfold [meets_def]; intro
  have b0 "line_of_kind (Byte 99 End) (text h a u) q" { have e1 "s2 = (text h a u)" { assumption }; have e2 "m2 = number_of h a u w v g" { assumption }; have e3 "l2 = 17008" { assumption }; have f1 "(text h a u) = s2" { rewrite [e1] }; have f2 "number_of h a u w v g = m2" { rewrite [e2] }; rewrite [f1]; assumption }
  have b1 "line_of_kind (Byte 100 (Byte 101 (Byte 102 (Byte 116 (Byte 121 (Byte 112 (Byte 101 End))))))) (text h a u) r" { have e1 "s2 = (text h a u)" { assumption }; have e2 "m2 = number_of h a u w v g" { assumption }; have e3 "l2 = 17008" { assumption }; have f1 "(text h a u) = s2" { rewrite [e1] }; have f2 "number_of h a u w v g = m2" { rewrite [e2] }; rewrite [f1]; assumption }
  have b3 "named_by (text h a u) q 1 r 3" { have e1 "s2 = (text h a u)" { assumption }; have e2 "m2 = number_of h a u w v g" { assumption }; have e3 "l2 = 17008" { assumption }; have f1 "(text h a u) = s2" { rewrite [e1] }; have f2 "number_of h a u w v g = m2" { rewrite [e2] }; rewrite [f1]; assumption }
  have b4 "back m b z d e y n h a u w v g t r 0 o4" { apply meets_at "s2" "m2" "l2" "r" "0" "o4" "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }
  have b5 "refers is_type (text h a u) q 2 r3" { have e1 "s2 = (text h a u)" { assumption }; have e2 "m2 = number_of h a u w v g" { assumption }; have e3 "l2 = 17008" { assumption }; have f1 "(text h a u) = s2" { rewrite [e1] }; have f2 "number_of h a u w v g = m2" { rewrite [e2] }; rewrite [f1]; assumption }
  have b6 "back m b z d e y n h a u w v g t r3 0 o3" { apply meets_at "s2" "m2" "l2" "r3" "0" "o3" "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" >> assumption }
  have b7 "closes_at (text h a u) q 2" { have e1 "s2 = (text h a u)" { assumption }; have e2 "m2 = number_of h a u w v g" { assumption }; have e3 "l2 = 17008" { assumption }; have f1 "(text h a u) = s2" { rewrite [e1] }; have f2 "number_of h a u w v g = m2" { rewrite [e2] }; rewrite [f1]; assumption }
  have e2 "m2 = number_of h a u w v g" { assumption }; apply back_c_def3 "m" "b" "z" "d" "e" "y" "n" "h" "a" "u" "w" "v" "g" "t" "c" "q" "r" "r3" "o3" "o4" >> assumption
qed

theorem only_tree: !s2 m2 l2 q k o. writes s2 m2 l2 q k o ==> meets s2 m2 l2 q k o
proof
  apply writes_induct
  { intro; apply meets_1 "s" "m" "l" "x" "k" >> { assumption | { probe; fail } } }
  { intro; apply meets_2 "s" "m" "l" "x" "y" "k" "a" "r" >> { assumption | { probe; fail } } }
  { intro; apply meets_3 "s" "m" "l" "x" "p" >> { assumption | { probe; fail } } }
  { intro; apply meets_4 "s" "m" "l" "x" "p" >> { assumption | { probe; fail } } }
  { intro; apply meets_5 "s" "m" "l" "x" "p" >> { assumption | { probe; fail } } }
  { intro; apply meets_6 "s" "m" "l" "x" "y" "z" "p" "a" "b" >> { assumption | { probe; fail } } }
  { intro; apply meets_7 "s" "m" "l" "x" "y" "t" "r" >> { assumption | { probe; fail } } }
  { intro; apply meets_8 "s" "m" "l" "x" "y" "p" "a" "f" "v" >> { assumption | { probe; fail } } }
  { intro; apply meets_9 "s" "m" "l" "x" "y" "p" "t" >> { assumption | { probe; fail } } }
  { intro; apply meets_10 "s" "m" "l" "x" "y" "i" "t" >> { assumption | { probe; fail } } }
  { intro; apply meets_11 "s" "m" "l" "x" "y" "z" "a" "f" >> { assumption | { probe; fail } } }
  { intro; apply meets_12 "s" "m" "l" "x" "y" "z" "a" "b" "f" >> { assumption | { probe; fail } } }
  { intro; apply meets_13 "s" "m" "l" "x" "y" "p" "t" >> { assumption | { probe; fail } } }
  { intro; apply meets_14 "s" "m" "l" "x" "y" "p" "t" >> { assumption | { probe; fail } } }
  { intro; apply meets_15 "s" "m" "l" "x" "y" "p" "t" >> { assumption | { probe; fail } } }
  { intro; apply meets_16 "s" "m" "l" "x" "y" "p" "t" >> { assumption | { probe; fail } } }
  { intro; apply meets_17 "s" "m" "l" "x" "y" "z" "q" "f" "t" >> { assumption | { probe; fail } } }
  { intro; apply meets_18 "s" "m" "l" "x" "y" "q" "f" "t" >> { assumption | { probe; fail } } }
  { intro; apply meets_19 "s" "m" "l" "x" "y" "q" "f" "t" >> { assumption | { probe; fail } } }
qed
