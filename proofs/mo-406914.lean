import OMAStatements.S_mo_406914

theorem OMA.solution : type_of% @OMA.S_mo_406914.main := by
  intro f hcont hdiff him
  have hfderiv_zero : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasFDerivAt f (0 : ℂ →L[ℝ] ℂ) z := by
    intro z hz
    have hopen : IsOpen (Metric.ball (0 : ℂ) 1) := Metric.isOpen_ball
    have hdf : HasDerivAt f (deriv f z) z :=
      (hdiff.differentiableAt (hopen.mem_nhds hz)).hasDerivAt
    have hfd : HasFDerivAt f
        ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv f z)).restrictScalars ℝ) z :=
      hdf.hasFDerivAt.restrictScalars ℝ
    have him_fd : HasFDerivAt (fun w : ℂ => (f w).im)
        (Complex.imCLM.comp
          ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv f z)).restrictScalars ℝ)) z :=
      Complex.imCLM.hasFDerivAt.comp z hfd
    have hev : (fun w : ℂ => (f w).im) =ᶠ[nhds z] (fun _ => (0 : ℝ)) := by
      filter_upwards [hopen.mem_nhds hz] with w hw
      exact him w (Metric.ball_subset_closedBall hw)
    have hzero_fd : HasFDerivAt (fun w : ℂ => (f w).im) (0 : ℂ →L[ℝ] ℝ) z :=
      (hasFDerivAt_const (0 : ℝ) z).congr_of_eventuallyEq hev
    have heq_map := him_fd.unique hzero_fd
    have him0 : (deriv f z).im = 0 := by
      have h1 := congrArg (fun L : ℂ →L[ℝ] ℝ => L 1) heq_map
      simpa using h1
    have hre0 : (deriv f z).re = 0 := by
      have hI := congrArg (fun L : ℂ →L[ℝ] ℝ => L Complex.I) heq_map
      simpa [mul_comm] using hI
    have hdz : deriv f z = 0 := Complex.ext hre0 him0
    rw [hdz] at hfd
    convert hfd using 1
    ext v
    simp
  have hconst_ball : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = f 0 := by
    intro z hz
    have hdiffR : DifferentiableOn ℝ f (Metric.ball (0 : ℂ) 1) := fun w hw =>
      (hfderiv_zero w hw).differentiableAt.differentiableWithinAt
    have hfzw : ∀ w ∈ Metric.ball (0 : ℂ) 1, fderivWithin ℝ f (Metric.ball (0 : ℂ) 1) w = 0 := by
      intro w hw
      rw [fderivWithin_of_isOpen Metric.isOpen_ball hw]
      exact (hfderiv_zero w hw).fderiv
    exact Convex.is_const_of_fderivWithin_eq_zero (convex_ball (0 : ℂ) 1) hdiffR hfzw hz
      (Metric.mem_ball_self zero_lt_one)
  refine ⟨f 0, ?_⟩
  have hclos : closure (Metric.ball (0 : ℂ) 1) = Metric.closedBall (0 : ℂ) 1 :=
    closure_ball (0 : ℂ) one_ne_zero
  intro z hz
  have hz' : z ∈ closure (Metric.ball (0 : ℂ) 1) := hclos.symm ▸ hz
  have hclosed : IsClosed (Metric.closedBall (0 : ℂ) 1 ∩ {w | f w = f 0}) := by
    have := hcont.preimage_isClosed_of_isClosed Metric.isClosed_closedBall
      (isClosed_singleton (x := f 0))
    simpa [Set.preimage, Set.mem_singleton_iff] using this
  have hsub : Metric.ball (0 : ℂ) 1 ⊆ Metric.closedBall (0 : ℂ) 1 ∩ {w | f w = f 0} :=
    fun w hw => ⟨Metric.ball_subset_closedBall hw, hconst_ball w hw⟩
  exact (hclosed.closure_subset_iff.mpr hsub hz').2
