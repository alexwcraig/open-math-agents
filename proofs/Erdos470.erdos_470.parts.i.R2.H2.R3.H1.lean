import OMAReductions.R_Erdos470_erdos_470_parts_i_R2_H2_R3

-- Step Erdos470.erdos_470.parts.i.R2.H2.R3.H1
/-! Divisors of an odd n are odd. If some d ∈ s is ≥ 3 the sum is ≥ 3; otherwise s ⊆ {1} and the sum is ≤ 1. -/

theorem OMA.solution : OMA.R_Erdos470_erdos_470_parts_i_R2_H2_R3.H1 := by
  intro n hn s hs h
  have hodd : ∀ d ∈ s, Odd d := fun d hd => hn.of_dvd_nat (Nat.dvd_of_mem_divisors (hs hd))
  by_cases hbig : ∃ d ∈ s, 3 ≤ d
  · obtain ⟨d, hd, h3⟩ := hbig
    have := Finset.single_le_sum (f := id) (fun i _ => Nat.zero_le i) hd
    simp only [id] at this
    omega
  · push Not at hbig
    have hsub : s ⊆ {1} := by
      intro d hd
      have h1 := hbig d hd
      have h2 := hodd d hd
      rw [Finset.mem_singleton]
      rcases h2 with ⟨k, rfl⟩
      omega
    have := Finset.sum_le_sum_of_subset (f := id) hsub
    simp only [id, Finset.sum_singleton] at this
    omega
