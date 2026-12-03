import OMAStatements.S_mo_457020

theorem OMA.solution : type_of% @OMA.S_mo_457020.main := by
  intro k hint
  set f : ℝ → ℝ := fun r => r ^ (2 * k + 1) / (1 - r ^ 2)
  set c : ℝ := (1 / 2 : ℝ) ^ (2 * k + 1) / 2
  have hc : 0 < c := by positivity
  have hnonneg : ∀ r ∈ Set.Ioo (1 / 2 : ℝ) 1, 0 ≤ f r := by
    intro r hr
    have h1 : 0 ≤ r := by linarith [hr.1]
    have h2 : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    dsimp [f]
    positivity
  have hlb : ∀ r ∈ Set.Icc (1 / 2 : ℝ) 1, r < 1 → c / (1 - r) ≤ f r := by
    intro r hr hr1
    have hr0 : 0 ≤ r := by linarith [hr.1]
    have hpow : (1 / 2 : ℝ) ^ (2 * k + 1) ≤ r ^ (2 * k + 1) :=
      pow_le_pow_left₀ (by norm_num) hr.1 (2 * k + 1)
    have h1mr : 0 < 1 - r := by linarith
    have h1pr : 1 + r ≤ 2 := by linarith
    have hden : 1 - r ^ 2 ≤ 2 * (1 - r) := by nlinarith
    have hden_pos : 0 < 1 - r ^ 2 := by nlinarith
    dsimp [f, c]
    rw [div_div, div_le_div_iff₀ (by positivity) hden_pos]
    calc (1 / 2 : ℝ) ^ (2 * k + 1) * (1 - r ^ 2)
        ≤ (1 / 2 : ℝ) ^ (2 * k + 1) * (2 * (1 - r)) :=
          mul_le_mul_of_nonneg_left hden (by positivity)
      _ ≤ r ^ (2 * k + 1) * (2 * (1 - r)) :=
          mul_le_mul_of_nonneg_right hpow (by positivity)
  set M : ℝ := ∫ r in (1 / 2 : ℝ)..1, f r
  set ε : ℝ := min (1 / 4 : ℝ) (Real.exp (-((max M 0 + 1) / c)) / 2)
  have hε_pos : 0 < ε := by positivity
  have hε_le1 : ε ≤ 1 / 4 := min_le_left _ _
  have hε_le2 : ε ≤ Real.exp (-((max M 0 + 1) / c)) / 2 := min_le_right _ _
  set b : ℝ := 1 - ε
  have hb1 : (1 / 2 : ℝ) ≤ b := by linarith
  have hb2 : b < 1 := by linarith
  have hint_left : IntervalIntegrable f MeasureTheory.volume (1 / 2) b :=
    hint.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc.mpr (Or.inl ⟨hb1, hb2.le⟩)))
  have hint_right : IntervalIntegrable f MeasureTheory.volume b 1 :=
    hint.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc.mpr (Or.inl ⟨hb1, hb2.le⟩)))
  have hright_nonneg : 0 ≤ ∫ r in b..1, f r := by
    apply intervalIntegral.integral_nonneg hb2.le
    intro r hr
    by_cases hr1 : r = 1
    · subst hr1; simp [f]
    · exact hnonneg r ⟨by linarith [hr.1], lt_of_le_of_ne hr.2 hr1⟩
  have hsplit : (∫ r in (1 / 2 : ℝ)..b, f r) + (∫ r in b..1, f r) = M :=
    intervalIntegral.integral_add_adjacent_intervals hint_left hint_right
  have hleM : (∫ r in (1 / 2 : ℝ)..b, f r) ≤ M := by linarith
  have hlog_deriv : ∀ r ∈ Set.uIcc (1 / 2 : ℝ) b,
      HasDerivAt (fun t : ℝ => -c * Real.log (1 - t)) (c / (1 - r)) r := by
    intro r hr
    rw [Set.uIcc_of_le hb1] at hr
    have h1mr : 1 - r ≠ 0 := by linarith [hr.2]
    have hsub : HasDerivAt (fun t : ℝ => 1 - t) (0 - 1) r :=
      (hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id r)
    have hlog : HasDerivAt (fun t : ℝ => Real.log (1 - t)) ((0 - 1) / (1 - r)) r :=
      hsub.log h1mr
    have hmul : HasDerivAt (fun t : ℝ => -c * Real.log (1 - t)) (-c * ((0 - 1) / (1 - r))) r :=
      hlog.const_mul (-c)
    have heq : -c * ((0 - 1) / (1 - r)) = c / (1 - r) := by ring
    rwa [heq] at hmul
  have hcont_g : ContinuousOn (fun r : ℝ => c / (1 - r)) (Set.uIcc (1 / 2 : ℝ) b) := by
    rw [Set.uIcc_of_le hb1]
    intro r hr
    exact (continuousAt_const.div (continuousAt_const.sub continuousAt_id)
      (by show 1 - r ≠ 0; linarith [hr.2])).continuousWithinAt
  have hint_g : IntervalIntegrable (fun r : ℝ => c / (1 - r)) MeasureTheory.volume (1 / 2) b :=
    hcont_g.intervalIntegrable
  have hge_g : (∫ r in (1 / 2 : ℝ)..b, c / (1 - r)) ≤ ∫ r in (1 / 2 : ℝ)..b, f r := by
    apply intervalIntegral.integral_mono_on hb1 hint_g hint_left
    intro r hr
    exact hlb r ⟨hr.1, hr.2.trans hb2.le⟩ (hr.2.trans_lt hb2)
  have hval_g : (∫ r in (1 / 2 : ℝ)..b, c / (1 - r)) = -c * Real.log (2 * ε) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hlog_deriv hint_g]
    have h1mb : 1 - b = ε := by dsimp [b]; ring
    rw [h1mb]
    have hlog2 : Real.log (2 * ε) = Real.log ε - Real.log (1 - (1 / 2 : ℝ)) := by
      have hhalf : (1 - (1 / 2 : ℝ)) = (2 : ℝ)⁻¹ := by norm_num
      rw [hhalf, Real.log_inv, sub_neg_eq_add, Real.log_mul (by norm_num) hε_pos.ne', add_comm]
    rw [hlog2]
    ring
  have h2ε : 2 * ε ≤ Real.exp (-((max M 0 + 1) / c)) := by linarith
  have hlog_le : Real.log (2 * ε) ≤ -((max M 0 + 1) / c) := by
    calc Real.log (2 * ε)
        ≤ Real.log (Real.exp (-((max M 0 + 1) / c))) :=
          Real.log_le_log (by positivity) h2ε
      _ = -((max M 0 + 1) / c) := Real.log_exp _
  have hbig : max M 0 + 1 ≤ -c * Real.log (2 * ε) := by
    have := mul_le_mul_of_nonneg_left hlog_le hc.le
    have hcancel : c * -((max M 0 + 1) / c) = -(max M 0 + 1) := by
      field_simp [hc.ne']
    linarith
  have hMle : M ≤ max M 0 := le_max_left M 0
  linarith
