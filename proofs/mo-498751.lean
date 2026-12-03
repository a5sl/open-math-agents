import OMAStatements.S_mo_498751

open OMA.S_mo_498751

private def mRes (r : ℕ) : ℕ :=
  min ((827 * r) % 991) (991 - (827 * r) % 991)

private lemma mRes_mod (b : ℕ) : mRes b = mRes (b % 991) := by
  unfold mRes
  have h : (827 * b) % 991 = (827 * (b % 991)) % 991 := by omega
  rw [h]

private lemma gap_eq_mRes {b : ℕ} (hb : 4 ≤ b) : gap b = mRes b := by
  have hb1 : 1 < b := by omega
  unfold gap mRes
  rw [dif_pos hb1]
  set v := (827 * b) % 991
  set q := (827 * b) / 991
  have hdiv : 827 * b = 991 * q + v := by
    have := Nat.div_add_mod (827 * b) 991
    omega
  have hvlt : v < 991 := Nat.mod_lt _ (by decide)
  have hq1 : 1 ≤ q := by omega
  apply le_antisymm
  · by_cases hv : v ≤ 991 - v
    · rw [min_eq_left hv]
      have hmem : q ∈ Finset.Ico 1 b := Finset.mem_Ico.mpr ⟨hq1, by omega⟩
      have hle := Finset.inf'_le (f := fun a => (991 * a - 827 * b) + (827 * b - 991 * a)) hmem
      have hval : (991 * q - 827 * b) + (827 * b - 991 * q) = v := by omega
      omega
    · rw [min_eq_right (by omega)]
      have hqb : q + 1 < b := by omega
      have hmem : q + 1 ∈ Finset.Ico 1 b := Finset.mem_Ico.mpr ⟨by omega, hqb⟩
      have hle := Finset.inf'_le (f := fun a => (991 * a - 827 * b) + (827 * b - 991 * a)) hmem
      have hval : (991 * (q + 1) - 827 * b) + (827 * b - 991 * (q + 1)) = 991 - v := by omega
      omega
  · rw [Finset.le_inf'_iff]
    intro a _
    by_cases ha : a ≤ q
    · have h1 : 991 * a ≤ 991 * q := Nat.mul_le_mul_left 991 ha
      have h2 : v ≤ 827 * b - 991 * a := by omega
      have h3 : min v (991 - v) ≤ v := min_le_left _ _
      omega
    · have ha' : q + 1 ≤ a := by omega
      have h1 : 991 * (q + 1) ≤ 991 * a := Nat.mul_le_mul_left 991 ha'
      have h2 : 991 - v ≤ 991 * a - 827 * b := by omega
      have h3 : min v (991 - v) ≤ 991 - v := min_le_right _ _
      omega

private lemma norm_unitAddCircle_eq_mRes (b : ℕ) :
    ‖((5 * ((b % 6 : ℕ) : ℝ) / 6 + 7 * (b : ℝ) / (6 * 991) : ℝ) : UnitAddCircle)‖ =
      (mRes b : ℝ) / 991 := by
  have hb6 : (b : ℝ) = 6 * ((b / 6 : ℕ) : ℝ) + ((b % 6 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod b 6).symm
  have hshift1 : ((5 * ((b % 6 : ℕ) : ℝ) / 6 + 7 * (b : ℝ) / (6 * 991) : ℝ) : UnitAddCircle) =
      ((827 * (b : ℝ) / 991 : ℝ) : UnitAddCircle) := by
    rw [QuotientAddGroup.eq]
    change -(5 * ((b % 6 : ℕ) : ℝ) / 6 + 7 * (b : ℝ) / (6 * 991)) + 827 * (b : ℝ) / 991 ∈
      AddSubgroup.zmultiples (1 : ℝ)
    refine ⟨((5 * (b / 6) : ℕ) : ℤ), ?_⟩
    have hc : (((5 * (b / 6) : ℕ) : ℤ) : ℝ) = 5 * ((b / 6 : ℕ) : ℝ) := by
      rw [Int.cast_natCast, Nat.cast_mul, Nat.cast_ofNat]
    dsimp only
    rw [zsmul_eq_mul, mul_one, hc]
    linarith
  rw [hshift1]
  set v := (827 * b) % 991
  set q := (827 * b) / 991
  have hdiv : (827 * (b : ℝ)) = 991 * (q : ℝ) + (v : ℝ) := by
    exact_mod_cast (Nat.div_add_mod (827 * b) 991).symm
  have hvlt : v < 991 := Nat.mod_lt _ (by decide)
  unfold mRes
  change ‖((827 * (b : ℝ) / 991 : ℝ) : UnitAddCircle)‖ = ((min v (991 - v) : ℕ) : ℝ) / 991
  by_cases hv : v ≤ 991 - v
  · rw [min_eq_left hv]
    have hshift2 : ((827 * (b : ℝ) / 991 : ℝ) : UnitAddCircle) =
        (((v : ℝ) / 991 : ℝ) : UnitAddCircle) := by
      rw [QuotientAddGroup.eq]
      change -(827 * (b : ℝ) / 991) + (v : ℝ) / 991 ∈ AddSubgroup.zmultiples (1 : ℝ)
      refine ⟨-(q : ℤ), ?_⟩
      simp only [zsmul_eq_mul, mul_one, Int.cast_neg, Int.cast_natCast]
      linarith
    rw [hshift2]
    have habs : |(v : ℝ) / 991| ≤ |(1 : ℝ)| / 2 := by
      rw [abs_of_nonneg (by positivity), abs_one]
      have : (v : ℝ) ≤ 495 := by exact_mod_cast (show v ≤ 495 by omega)
      linarith
    rw [(AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr habs,
      abs_of_nonneg (by positivity)]
  · rw [min_eq_right (by omega)]
    have hshift2 : ((827 * (b : ℝ) / 991 : ℝ) : UnitAddCircle) =
        ((-(((991 - v : ℕ) : ℝ) / 991) : ℝ) : UnitAddCircle) := by
      rw [QuotientAddGroup.eq]
      change -(827 * (b : ℝ) / 991) + -(((991 - v : ℕ) : ℝ) / 991) ∈
        AddSubgroup.zmultiples (1 : ℝ)
      refine ⟨-((q + 1 : ℕ) : ℤ), ?_⟩
      simp only [zsmul_eq_mul, mul_one]
      have hvsub : ((991 - v : ℕ) : ℝ) = 991 - (v : ℝ) := by
        exact_mod_cast Nat.cast_sub (by omega : v ≤ 991)
      rw [hvsub]
      push_cast
      linarith
    rw [hshift2]
    have habs : |-(((991 - v : ℕ) : ℝ) / 991)| ≤ |(1 : ℝ)| / 2 := by
      rw [abs_neg, abs_of_nonneg (by positivity), abs_one]
      have : ((991 - v : ℕ) : ℝ) ≤ 495 := by exact_mod_cast (show 991 - v ≤ 495 by omega)
      linarith
    rw [(AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr habs,
      abs_neg, abs_of_nonneg (by positivity)]

private lemma min_conv_small (v : ℕ) (hv : v < 991)
    (h : 2 * min v (991 - v) <
      min ((v + 984) % 991) (991 - (v + 984) % 991) +
      min ((v + 7) % 991) (991 - (v + 7) % 991)) :
    v ≤ 6 ∨ 985 ≤ v := by
  omega

private lemma res_of_v (v : ℕ) (hv : v < 991) (hs : v ≤ 6 ∨ 985 ≤ v) :
    (284 * v) % 991 ∈ ([0, 139, 145, 278, 284, 423, 429, 562, 568, 707, 713, 846, 852] : List ℕ) := by
  have hcases : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨
      v = 985 ∨ v = 986 ∨ v = 987 ∨ v = 988 ∨ v = 989 ∨ v = 990 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide

private lemma convex_res_check (r : ℕ) (hr : r < 991)
    (hconv : 2 * mRes r < mRes ((r + 985) % 991) + mRes ((r + 6) % 991)) :
    r ∈ ([0, 139, 145, 278, 284, 423, 429, 562, 568, 707, 713, 846, 852] : List ℕ) := by
  set v := (827 * r) % 991
  have hvlt : v < 991 := Nat.mod_lt _ (by decide)
  have hvp : (827 * ((r + 6) % 991)) % 991 = (v + 7) % 991 := by omega
  have hvm : (827 * ((r + 985) % 991)) % 991 = (v + 984) % 991 := by omega
  unfold mRes at hconv
  rw [hvp, hvm] at hconv
  have hv_small : v ≤ 6 ∨ 985 ≤ v := min_conv_small v hvlt hconv
  have hr_eq : r = (284 * v) % 991 := by
    have h1 : (284 * (827 * r)) % 991 = (284 * v) % 991 := by
      dsimp [v]
      rw [Nat.mul_mod 284 (827 * r), Nat.mul_mod 284 ((827 * r) % 991), Nat.mod_mod]
    have h2 : (284 * (827 * r)) % 991 = r := by
      have : 284 * (827 * r) = 237 * 991 * r + r := by ring
      rw [this]
      omega
    omega
  rw [hr_eq]
  exact res_of_v v hvlt hv_small

theorem OMA.solution : type_of% @OMA.S_mo_498751.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro r
    unfold branch
    have h1 : Continuous (fun x : ℝ =>
        ‖((5 * (r.val : ℝ) / 6 + 7 * x / (6 * 991) : ℝ) : UnitAddCircle)‖) := by
      have hlin : Continuous (fun x : ℝ => 5 * (r.val : ℝ) / 6 + 7 * x / (6 * 991)) := by
        fun_prop
      exact continuous_norm.comp (continuous_quotient_mk'.comp hlin)
    have h2 : Continuous (fun x : ℝ => 1 - 164 * x / 991) := by fun_prop
    have hmax : Continuous (fun x : ℝ =>
        max ‖((5 * (r.val : ℝ) / 6 + 7 * x / (6 * 991) : ℝ) : UnitAddCircle)‖
          (1 - 164 * x / 991)) := h1.max h2
    exact hmax.continuousOn.div continuousOn_id (fun x hx => ne_of_gt hx)
  · intro b hb
    unfold err branch
    rw [norm_unitAddCircle_eq_mRes b]
    have hbpos : (0 : ℝ) < (b : ℝ) := by positivity
    have hdiv_eq : ∀ c : ℝ, c / (991 * (b : ℝ)) = (c / 991) / (b : ℝ) := by
      intro c; ring
    rw [hdiv_eq]
    congr 1
    by_cases hb4 : 4 ≤ b
    · rw [gap_eq_mRes hb4]
      symm
      apply max_eq_left
      by_cases hb7 : 7 ≤ b
      · have h1 : 1 - 164 * (b : ℝ) / 991 ≤ 0 := by
          have : (7 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb7
          linarith
        have h2 : (0 : ℝ) ≤ (mRes b : ℝ) / 991 := by positivity
        linarith
      · have hcases : b = 4 ∨ b = 5 ∨ b = 6 := by omega
        rcases hcases with rfl | rfl | rfl <;> norm_num [mRes]
    · have hcases : b = 2 ∨ b = 3 := by omega
      rcases hcases with rfl | rfl
      · have hgap2 : gap 2 = 663 := by decide
        have hm2 : mRes 2 = 328 := by decide
        rw [hgap2, hm2]
        norm_num
      · have hgap3 : gap 3 = 499 := by decide
        have hm3 : mRes 3 = 492 := by decide
        rw [hgap3, hm3]
        norm_num
  · intro b hb
    have herr_lt : ∀ x y : ℕ, 0 < x → 0 < y →
        (err x < err y ↔ gap x * y < gap y * x) := by
      intro x y hx hy
      unfold err
      have hxR : (0 : ℝ) < (x : ℝ) := by positivity
      have hyR : (0 : ℝ) < (y : ℝ) := by positivity
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      constructor
      · intro h
        have h' : ((gap x * y : ℕ) : ℝ) < ((gap y * x : ℕ) : ℝ) := by
          push_cast; nlinarith
        exact_mod_cast h'
      · intro h
        have h' : ((gap x * y : ℕ) : ℝ) < ((gap y * x : ℕ) : ℝ) := by exact_mod_cast h
        push_cast at h'
        nlinarith
    have hlm_iff : localMinimum b ↔
        gap b * (b - 6) < gap (b - 6) * b ∧ gap b * (b + 6) < gap (b + 6) * b := by
      unfold localMinimum
      rw [herr_lt b (b - 6) (by omega) (by omega), herr_lt b (b + 6) (by omega) (by omega)]
    rw [hlm_iff]
    by_cases hb10 : 10 ≤ b
    · have hg0 : gap b = mRes (b % 991) := by rw [gap_eq_mRes (by omega), mRes_mod]
      have hgp : gap (b + 6) = mRes ((b % 991 + 6) % 991) := by
        rw [gap_eq_mRes (by omega), mRes_mod]
        have : (b + 6) % 991 = (b % 991 + 6) % 991 := by omega
        rw [this]
      have hgm : gap (b - 6) = mRes ((b % 991 + 985) % 991) := by
        rw [gap_eq_mRes (by omega), mRes_mod]
        have : (b - 6) % 991 = (b % 991 + 985) % 991 := by omega
        rw [this]
      rw [hg0, hgp, hgm]
      set r := b % 991
      have hrlt : r < 991 := Nat.mod_lt b (by decide)
      constructor
      · rintro ⟨h1, h2⟩
        have hconv : 2 * mRes r < mRes ((r + 985) % 991) + mRes ((r + 6) % 991) := by
          have hsum : mRes r * (b - 6) + mRes r * (b + 6) <
              mRes ((r + 985) % 991) * b + mRes ((r + 6) % 991) * b := Nat.add_lt_add h1 h2
          have hlhs : mRes r * (b - 6) + mRes r * (b + 6) = 2 * mRes r * b := by
            have : (b - 6) + (b + 6) = 2 * b := by omega
            calc mRes r * (b - 6) + mRes r * (b + 6)
                = mRes r * ((b - 6) + (b + 6)) := (Nat.mul_add _ _ _).symm
              _ = mRes r * (2 * b) := by rw [this]
              _ = 2 * mRes r * b := by ring
          have hrhs : mRes ((r + 985) % 991) * b + mRes ((r + 6) % 991) * b =
              (mRes ((r + 985) % 991) + mRes ((r + 6) % 991)) * b := (Nat.add_mul _ _ _).symm
          rw [hlhs, hrhs] at hsum
          exact Nat.lt_of_mul_lt_mul_right hsum
        have hcand := convex_res_check r hrlt hconv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hcand ⊢
        rcases hcand with h | h | h | h | h | h | h | h | h | h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exfalso; rw [h] at h1; have : r ≤ b := Nat.mod_le b 991
          have hm1 : mRes 145 = 4 := by decide
          have hm2 : mRes ((145 + 985) % 991) = 3 := by decide
          rw [hm1, hm2] at h1; omega
        · exfalso; rw [h] at h2
          have hm1 : mRes 278 = 6 := by decide
          have hm2 : mRes ((278 + 6) % 991) = 1 := by decide
          rw [hm1, hm2] at h2; omega
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exfalso; rw [h] at h1; have : r ≤ b := Nat.mod_le b 991
          have hm1 : mRes 429 = 5 := by decide
          have hm2 : mRes ((429 + 985) % 991) = 2 := by decide
          rw [hm1, hm2] at h1; omega
        · exfalso; rw [h] at h2
          have hm1 : mRes 562 = 5 := by decide
          have hm2 : mRes ((562 + 6) % 991) = 2 := by decide
          rw [hm1, hm2] at h2; omega
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
        · exfalso; rw [h] at h1; have : r ≤ b := Nat.mod_le b 991
          have hm1 : mRes 713 = 6 := by decide
          have hm2 : mRes ((713 + 985) % 991) = 1 := by decide
          rw [hm1, hm2] at h1; omega
        · exfalso; rw [h] at h2
          have hm1 : mRes 846 = 4 := by decide
          have hm2 : mRes ((846 + 6) % 991) = 3 := by decide
          rw [hm1, hm2] at h2; omega
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
      · intro hmem
        have hrb : r ≤ b := Nat.mod_le b 991
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with h | h | h | h | h | h | h <;> rw [h]
        · have h0 : mRes 0 = 0 := by decide
          have hm : mRes ((0 + 985) % 991) = 7 := by decide
          have hp : mRes ((0 + 6) % 991) = 7 := by decide
          rw [h0, hm, hp]; omega
        · have h0 : mRes 139 = 3 := by decide
          have hm : mRes ((139 + 985) % 991) = 10 := by decide
          have hp : mRes ((139 + 6) % 991) = 4 := by decide
          rw [h0, hm, hp]; omega
        · have h0 : mRes 284 = 1 := by decide
          have hm : mRes ((284 + 985) % 991) = 6 := by decide
          have hp : mRes ((284 + 6) % 991) = 8 := by decide
          rw [h0, hm, hp]; omega
        · have h0 : mRes 423 = 2 := by decide
          have hm : mRes ((423 + 985) % 991) = 9 := by decide
          have hp : mRes ((423 + 6) % 991) = 5 := by decide
          rw [h0, hm, hp]; omega
        · have h0 : mRes 568 = 2 := by decide
          have hm : mRes ((568 + 985) % 991) = 5 := by decide
          have hp : mRes ((568 + 6) % 991) = 9 := by decide
          rw [h0, hm, hp]; omega
        · have h0 : mRes 707 = 1 := by decide
          have hm : mRes ((707 + 985) % 991) = 8 := by decide
          have hp : mRes ((707 + 6) % 991) = 6 := by decide
          rw [h0, hm, hp]; omega
        · have h0 : mRes 852 = 3 := by decide
          have hm : mRes ((852 + 985) % 991) = 4 := by decide
          have hp : mRes ((852 + 6) % 991) = 10 := by decide
          rw [h0, hm, hp]; omega
    · have hcases : b = 8 ∨ b = 9 := by omega
      rcases hcases with rfl | rfl
      · have h8 : gap 8 = 321 := by decide
        have h14 : gap 14 = 314 := by decide
        rw [h8, h14]
        constructor
        · rintro ⟨_, h2⟩; omega
        · decide
      · have h9 : gap 9 = 485 := by decide
        have h15 : gap 15 = 478 := by decide
        rw [h9, h15]
        constructor
        · rintro ⟨_, h2⟩; omega
        · decide
