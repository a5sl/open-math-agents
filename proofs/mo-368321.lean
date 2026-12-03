import OMAStatements.S_mo_368321

theorem OMA.solution : type_of% @OMA.S_mo_368321.main := by
  intro f g T x t b hfg hg hTf hT
  refine ⟨?_, ?_⟩
  · have h1 := (Real.hasDerivAt_exp (T t)).comp t hT
    rwa [hTf] at h1
  · have hf : HasDerivAt f (g x) x := hfg x
    have hexp : HasDerivAt (fun y => Real.exp (f y)) (Real.exp (f x) * g x) x :=
      (Real.hasDerivAt_exp (f x)).comp x hf
    have hmul : HasDerivAt (fun y => Real.exp (f y) * g y)
        (Real.exp (f x) * g x * g x + Real.exp (f x) * b) x := hexp.mul hg
    have heq : Real.exp (f x) * g x * g x + Real.exp (f x) * b =
        Real.exp (f x) * (b + g x ^ 2) := by ring
    rwa [heq] at hmul
