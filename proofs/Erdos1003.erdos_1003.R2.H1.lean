import OMAReductions.R_Erdos1003_erdos_1003_R2

-- Step Erdos1003.erdos_1003.R2.H1
/-! Witness: φ 1 = φ 2 = 1. -/

theorem OMA.solution : OMA.R_Erdos1003_erdos_1003_R2.H1 := by
  exact ⟨1, by decide⟩
