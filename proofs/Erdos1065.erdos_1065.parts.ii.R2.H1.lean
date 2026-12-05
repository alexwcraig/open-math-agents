import OMAReductions.R_Erdos1065_erdos_1065_parts_ii_R2

-- Step Erdos1065.erdos_1065.parts.ii.R2.H1
/-! Witness: 3 = 2^0 * 3^0 * 2 + 1 with 3 and 2 prime. -/

theorem OMA.solution : OMA.R_Erdos1065_erdos_1065_parts_ii_R2.H1 := by
  exact ⟨3, 2, 0, 0, by norm_num⟩
