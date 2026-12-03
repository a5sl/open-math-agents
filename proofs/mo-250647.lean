import OMAStatements.S_mo_250647

theorem OMA.solution : type_of% @OMA.S_mo_250647.main := by
  have hinner : ∀ x : ℝ, (∫ y in (0 : ℝ)..1, (x - y) ^ 2) = x ^ 2 - x + 1 / 3 := by
    intro x
    have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => x ^ 2 * t - x * t ^ 2 + t ^ 3 / 3) ((x - y) ^ 2) y := by
      intro y _
      have h1 : HasDerivAt (fun t : ℝ => x ^ 2 * t) (x ^ 2 * 1) y :=
        (hasDerivAt_id y).const_mul (x ^ 2)
      have h2 : HasDerivAt (fun t : ℝ => x * t ^ 2) (x * (2 * y ^ 1)) y :=
        ((hasDerivAt_pow 2 y).const_mul x)
      have h3 : HasDerivAt (fun t : ℝ => t ^ 3 / 3) ((3 * y ^ 2) / 3) y :=
        (hasDerivAt_pow 3 y).div_const 3
      have hsum : HasDerivAt (fun t : ℝ => x ^ 2 * t - x * t ^ 2 + t ^ 3 / 3)
          (x ^ 2 * 1 - x * (2 * y ^ 1) + (3 * y ^ 2) / 3) y :=
        (h1.sub h2).add h3
      have heq : x ^ 2 * 1 - x * (2 * y ^ 1) + (3 * y ^ 2) / 3 = (x - y) ^ 2 := by ring
      rwa [heq] at hsum
    have hint : IntervalIntegrable (fun y : ℝ => (x - y) ^ 2) MeasureTheory.volume 0 1 :=
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    ring
  simp_rw [hinner]
  have houter : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => t ^ 3 / 3 - t ^ 2 / 2 + t / 3) (x ^ 2 - x + 1 / 3) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => t ^ 3 / 3) ((3 * x ^ 2) / 3) x :=
      (hasDerivAt_pow 3 x).div_const 3
    have h2 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) ((2 * x ^ 1) / 2) x :=
      (hasDerivAt_pow 2 x).div_const 2
    have h3 : HasDerivAt (fun t : ℝ => t / 3) (1 / 3) x :=
      (hasDerivAt_id x).div_const 3
    have hsum : HasDerivAt (fun t : ℝ => t ^ 3 / 3 - t ^ 2 / 2 + t / 3)
        ((3 * x ^ 2) / 3 - (2 * x ^ 1) / 2 + 1 / 3) x :=
      (h1.sub h2).add h3
    have heq : (3 * x ^ 2) / 3 - (2 * x ^ 1) / 2 + 1 / 3 = x ^ 2 - x + 1 / 3 := by ring
    rwa [heq] at hsum
  have hint2 : IntervalIntegrable (fun x : ℝ => x ^ 2 - x + 1 / 3) MeasureTheory.volume 0 1 :=
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt houter hint2]
  norm_num
