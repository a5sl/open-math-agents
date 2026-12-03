import OMAStatements.S_mo_132869

theorem OMA.solution : type_of% @OMA.S_mo_132869.main := by
  refine ⟨?_, ?_⟩
  · intro hsum
    have hpi : Real.pi < 4 := Real.pi_lt_four
    have hpi0 : 0 < Real.pi := Real.pi_pos
    have hpisq : Real.pi ^ 2 < 16 := by nlinarith
    have hle : ∀ n : ℕ, (1 / 5 : ℝ) * (1 / (n : ℝ)) ≤
        1 / Real.sqrt (1 + (Real.pi * (n : ℝ)) ^ 2) := by
      intro n
      cases n with
      | zero =>
        simp
      | succ k =>
        have hn : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
        have hnsq : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
        have hsq : 1 + (Real.pi * ((k + 1 : ℕ) : ℝ)) ^ 2 ≤ (5 * ((k + 1 : ℕ) : ℝ)) ^ 2 := by
          have h1 : (Real.pi * ((k + 1 : ℕ) : ℝ)) ^ 2 = Real.pi ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 := by
            ring
          nlinarith
        have hsqrt : Real.sqrt (1 + (Real.pi * ((k + 1 : ℕ) : ℝ)) ^ 2) ≤ 5 * ((k + 1 : ℕ) : ℝ) := by
          calc Real.sqrt (1 + (Real.pi * ((k + 1 : ℕ) : ℝ)) ^ 2)
              ≤ Real.sqrt ((5 * ((k + 1 : ℕ) : ℝ)) ^ 2) := Real.sqrt_le_sqrt hsq
            _ = 5 * ((k + 1 : ℕ) : ℝ) := Real.sqrt_sq (by positivity)
        have hpos1 : 0 < Real.sqrt (1 + (Real.pi * ((k + 1 : ℕ) : ℝ)) ^ 2) := by positivity
        rw [show (1 / 5 : ℝ) * (1 / ((k + 1 : ℕ) : ℝ)) = 1 / (5 * ((k + 1 : ℕ) : ℝ)) by ring]
        exact one_div_le_one_div_of_le hpos1 hsqrt
    have hsum' : Summable (fun n : ℕ => (1 / 5 : ℝ) * (1 / (n : ℝ))) :=
      Summable.of_nonneg_of_le (fun n => by positivity) hle hsum
    have hharm : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ)) := by
      have := hsum'.mul_left 5
      simpa [mul_assoc] using this
    exact Real.not_summable_one_div_natCast hharm
  · rw [← summable_nat_add_iff 1]
    have hbase : Summable (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) :=
      (summable_nat_add_iff (f := fun m : ℕ => (1 : ℝ) / (m : ℝ) ^ 2) 1).mpr
        (Real.summable_one_div_nat_pow.mpr (by norm_num))
    refine Summable.of_nonneg_of_le (fun n => by positivity) ?_ hbase
    intro n
    have hpi : 1 ≤ Real.pi := by linarith [Real.two_le_pi]
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ 2 := by positivity
    apply one_div_le_one_div_of_le hpos
    have hmul : ((n + 1 : ℕ) : ℝ) ≤ Real.pi * ((n + 1 : ℕ) : ℝ) :=
      le_mul_of_one_le_left (by positivity) hpi
    have hsq : ((n + 1 : ℕ) : ℝ) ^ 2 ≤ (Real.pi * ((n + 1 : ℕ) : ℝ)) ^ 2 := by
      nlinarith
    linarith
