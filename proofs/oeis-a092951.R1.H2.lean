import OMAReductions.R_oeis_a092951_R1

-- Step oeis-a092951.R1.H2
/-! A prime p in s is at most the sup of the primes of s, and p ≥ 2. -/

theorem OMA.solution : OMA.R_oeis_a092951_R1.H2 := by
  rintro s ⟨p, hps, hp⟩ h
  have : p ≤ (s.filter Nat.Prime).sup id := Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨hps, hp⟩)
  have := hp.two_le
  omega
