import OMAReductions.R_oeis_a400690_R1

-- Step oeis-a400690.R1.H2
/-! Each r in [3,10] ∪ [200,207] shares a factor 2, 3, 5 or 7 with 210 = 2·3·5·7, so 210m + r has that
small prime as a proper divisor once 210m + r > 7. -/

theorem OMA.solution : OMA.R_oeis_a400690_R1.H2 := by
  intro m r hr hgt hp
  rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> interval_cases r <;>
  first
  | (have := hp.eq_one_or_self_of_dvd 2 (by omega); omega)
  | (have := hp.eq_one_or_self_of_dvd 3 (by omega); omega)
  | (have := hp.eq_one_or_self_of_dvd 5 (by omega); omega)
  | (have := hp.eq_one_or_self_of_dvd 7 (by omega); omega)
