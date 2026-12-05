import OMAReductions.R_Erdos936_erdos_936_variants_factorial_add_one_R1_H3_R1

-- Step Erdos936.erdos_936.variants.factorial_add_one.R1.H3.R1.H2
/-! rad(xy) ≤ rad x · rad y: the prime factors of xy are the union of those of x and y, and
∏(A ∪ B) · ∏(A ∩ B) = ∏A · ∏B with ∏(A ∩ B) ≥ 1. -/

theorem OMA.solution : OMA.R_Erdos936_erdos_936_variants_factorial_add_one_R1_H3_R1.H2 := by
  intro x y hx hy
  rw [Nat.primeFactors_mul hx hy, ← Finset.prod_union_inter]
  apply Nat.le_mul_of_pos_right
  exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1).pos
