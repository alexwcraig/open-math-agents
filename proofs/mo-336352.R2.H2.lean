import OMAReductions.R_mo_336352_R2

-- Step mo-336352.R2.H2
/-! Take a = (d+b)/(4b−1) and c = (n²+b)/d. Then 4ab − a − b = a(4b−1) − b = d, so c·d − b = n². -/

theorem OMA.solution : OMA.R_mo_336352_R2.H2 := by
  rintro n b d hb hd ⟨c, hc⟩ ⟨a, ha⟩
  refine ⟨a, c, ?_, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos a with h0 | h0
    · subst h0; omega
    · exact_mod_cast h0
  · rcases Nat.eq_zero_or_pos c with h0 | h0
    · subst h0; omega
    · exact_mod_cast h0
  · have hb4 : ((4 * b - 1 : ℕ) : ℤ) = 4 * b - 1 := by push_cast [show 1 ≤ 4 * b by omega]; ring
    have ha' : (d : ℤ) + b = (4 * b - 1) * a := by rw [← hb4]; exact_mod_cast ha
    have hc' : (n : ℤ) ^ 2 + b = d * c := by exact_mod_cast hc
    have : (4 * (a:ℤ) * b - a - b) = d := by linear_combination ha'.symm
    rw [this]; linear_combination hc'
