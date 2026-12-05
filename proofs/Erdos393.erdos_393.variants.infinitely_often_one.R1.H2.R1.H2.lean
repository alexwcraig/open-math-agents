import OMAReductions.R_Erdos393_erdos_393_variants_infinitely_often_one_R1_H2_R1

-- Step Erdos393.erdos_393.variants.infinitely_often_one.R1.H2.R1.H2
-- gcd(b - a, a) = gcd(b, a) and gcd(b - a, b) = gcd(a, b), so b - a is coprime to both a and b.

theorem OMA.solution : OMA.R_Erdos393_erdos_393_variants_infinitely_often_one_R1_H2_R1.H2 := by
  intro a b hab h
  have h1 : (b - a).Coprime a := by
    rw [Nat.Coprime, Nat.gcd_sub_self_left hab.le, Nat.gcd_comm]; exact h
  have h2 : (b - a).Coprime b := by
    rw [Nat.Coprime, Nat.gcd_self_sub_left hab.le]; exact h
  exact Nat.Coprime.mul_right h1 h2
