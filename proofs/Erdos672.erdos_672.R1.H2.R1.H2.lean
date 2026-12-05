import OMAReductions.R_Erdos672_erdos_672_R1_H2_R1

-- Step Erdos672.erdos_672.R1.H2.R1.H2
-- Take b = ∏ r^(v_r(m)/p) over the prime factors r of m; then b^p = ∏ r^(v_r(m)) = m.

theorem OMA.solution : OMA.R_Erdos672_erdos_672_R1_H2_R1.H2 := by
  intro m p hm h
  refine ⟨∏ r ∈ m.primeFactors, r ^ (m.factorization r / p), ?_⟩
  rw [← Finset.prod_pow]
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hm]
  rw [Nat.prod_factorization_eq_prod_primeFactors]
  refine Finset.prod_congr rfl fun r hr => ?_
  rw [← pow_mul, Nat.div_mul_cancel (h r hr)]
