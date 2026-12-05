import OMAReductions.R_OeisA51903_conjecture1_R1_H2_R1

-- Step OeisA51903.conjecture1.R1.H2.R1.H2
/-! m(r+1) − 1 = rm + (m−1). Divisibility by tr forces r ∣ m − 1; writing m − 1 = rq, the number is r(m + q),
and tr ∣ r(m+q) ↔ t ∣ m + q. -/

theorem OMA.solution : OMA.R_OeisA51903_conjecture1_R1_H2_R1.H2 := by
  intro m t r hm hr
  have key : m * (r + 1) - 1 = r * m + (m - 1) := by
    rcases m with _ | m
    · omega
    · simp; ring_nf; omega
  rw [key]
  constructor
  · intro h
    have hr' : r ∣ m - 1 := (Nat.dvd_add_right (dvd_mul_right r m)).mp ((Dvd.intro_left t rfl).trans h)
    refine ⟨hr', ?_⟩
    obtain ⟨q, hq⟩ := hr'
    rw [hq, Nat.mul_div_cancel_left q hr]
    rw [hq, ← mul_add, mul_comm t r] at h
    exact Nat.dvd_of_mul_dvd_mul_left hr h
  · rintro ⟨⟨q, hq⟩, ht⟩
    rw [hq, Nat.mul_div_cancel_left q hr] at ht
    rw [hq, ← mul_add, mul_comm t r]
    exact Nat.mul_dvd_mul_left r ht
