import OMAReductions.R_oeis_a162657_R1_H1_R1

-- Step oeis-a162657.R1.H1.R1.H2
-- σ₁(m) is the sum of the divisors of m (Mathlib's `ArithmeticFunction.sigma_one_apply`).

theorem OMA.solution : OMA.R_oeis_a162657_R1_H1_R1.H2 := by
  intro m
  exact (ArithmeticFunction.sigma_one_apply m).symm
