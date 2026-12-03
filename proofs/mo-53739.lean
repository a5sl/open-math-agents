import OMAStatements.S_mo_53739

theorem OMA.solution : type_of% @OMA.S_mo_53739.main := by
  intro c hc
  refine ⟨?_, by norm_num, by norm_num, by norm_num⟩
  intro x hx
  have hpos : 0 < x + c := by linarith
  have hne : x + c ≠ 0 := hpos.ne'
  have hlin : HasDerivAt (fun y : ℝ => y + c) 1 x := (hasDerivAt_id x).add_const c
  refine ⟨?_, ?_⟩
  · have h1 : HasDerivAt (fun y : ℝ => (y + c)⁻¹) (-1 / (x + c) ^ 2) x := hlin.inv hne
    have heq : -1 / (x + c) ^ 2 = -((x + c) ^ 2)⁻¹ := by ring
    rwa [heq] at h1
  · have h2 : HasDerivAt (fun y : ℝ => -((y + c) ^ 2)⁻¹)
        (-(-(2 * (x + c) ^ 1 * 1) / ((x + c) ^ 2) ^ 2)) x :=
      ((hlin.pow 2).inv (pow_ne_zero 2 hne)).neg
    have heq : -(-(2 * (x + c) ^ 1 * 1) / ((x + c) ^ 2) ^ 2) = 2 * ((x + c)⁻¹) ^ 3 := by
      field_simp [hne]
    rwa [heq] at h2
