import OMAReductions.R_mse_3219050_R1_H3_R2

-- Step mse-3219050.R1.H3.R2.H1
/-! With n = d·k and d odd, 2^k + a divides (2^k)^d + a^d = 2^n + a^d, and
1 < 2^k + a < 2^n + a^d, so 2^n + a^d is composite. -/

theorem OMA.solution : OMA.R_mse_3219050_R1_H3_R2.H1 := by
  rintro n a d ha hd hodd ⟨k, rfl⟩ hp
  have hdvd : 2 ^ k + a ∣ (2 ^ k) ^ d + a ^ d := hodd.nat_add_dvd_pow_add_pow _ _
  rw [← pow_mul, mul_comm k d] at hdvd
  have h2 : a < a ^ d := by
    calc a = a ^ 1 := (pow_one a).symm
      _ < a ^ d := Nat.pow_lt_pow_right ha hd
  have h3 : 2 ^ k ≤ 2 ^ (d * k) := Nat.pow_le_pow_right two_pos (Nat.le_mul_of_pos_left k (by omega))
  have h4 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  rcases (Nat.dvd_prime hp).mp hdvd with h | h <;> omega
