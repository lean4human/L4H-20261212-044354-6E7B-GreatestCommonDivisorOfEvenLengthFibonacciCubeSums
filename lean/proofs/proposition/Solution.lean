import Target

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  have no_nat_half (n : ℕ) : (n : ℚ) ≠ 1 / 2 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · norm_num
    · have h : (1 : ℚ) ≤ n := by exact_mod_cast hn
      linarith
  intro h
  have htwo := h 2 (by norm_num) (by norm_num)
  dsimp only at htwo
  norm_num at htwo
  exact no_nat_half _ htwo
