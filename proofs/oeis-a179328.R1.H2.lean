import OMAReductions.R_oeis_a179328_R1

-- Step oeis-a179328.R1.H2
/-! sInf of a nonempty set of naturals is a member, and members are prime, hence positive. -/

theorem OMA.solution : OMA.R_oeis_a179328_R1.H2 := by
  intro S hS hne
  exact (hS _ (Nat.sInf_mem hne)).pos
