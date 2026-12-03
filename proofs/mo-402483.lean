import OMAStatements.S_mo_402483

theorem OMA.solution : type_of% @OMA.S_mo_402483.main := by
  intro f g x b hpos hf hg
  have hfx : f x ≠ 0 := hpos.ne'
  refine ⟨?_, ?_, ?_⟩
  · exact hf.inv hfx
  · have h2 : HasDerivAt (fun t => -(g t) / (f t) ^ 2)
        ((-b * f x ^ 2 - -g x * (2 * f x ^ 1 * g x)) / (f x ^ 2) ^ 2) x :=
      hg.neg.div (hf.pow 2) (pow_ne_zero 2 hfx)
    have heq : (-b * f x ^ 2 - -g x * (2 * f x ^ 1 * g x)) / (f x ^ 2) ^ 2 =
        (2 * g x ^ 2 - f x * b) / f x ^ 3 := by
      field_simp [hfx]
      ring
    rwa [heq] at h2
  · have hcube : 0 < f x ^ 3 := pow_pos hpos 3
    constructor
    · intro h
      exact div_nonneg (by linarith) hcube.le
    · intro h
      have hnum : 0 ≤ 2 * g x ^ 2 - f x * b := by
        have := mul_nonneg h hcube.le
        rwa [div_mul_cancel₀ _ hcube.ne'] at this
      linarith
