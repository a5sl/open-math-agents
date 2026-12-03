import OMAStatements.S_mo_173520

theorem OMA.solution : type_of% @OMA.S_mo_173520.main := by
  intro a b hcop ha hb
  have hab : a + b ≤ a * b := by nlinarith
  refine ⟨?_, ?_⟩
  · rintro ⟨i, j, hij⟩
    have heq : a * b = (i + 1) * a + (j + 1) * b := by
      have h1 : a * b = i * a + j * b + a + b := by omega
      linarith
    have hda : a ∣ (j + 1) * b := by
      refine ⟨b - (i + 1), ?_⟩
      have h1 : (i + 1) * a ≤ a * b := by omega
      have h2 : i + 1 ≤ b := by nlinarith
      zify [h2] at heq ⊢
      linarith
    have hdb : b ∣ (i + 1) * a := by
      refine ⟨a - (j + 1), ?_⟩
      have h1 : (j + 1) * b ≤ a * b := by omega
      have h2 : j + 1 ≤ a := by nlinarith
      zify [h2] at heq ⊢
      linarith
    have hja : a ∣ j + 1 := (hcop.dvd_mul_right).mp hda
    have hib : b ∣ i + 1 := (hcop.symm.dvd_mul_right).mp hdb
    have hja' : a ≤ j + 1 := Nat.le_of_dvd (Nat.succ_pos j) hja
    have hib' : b ≤ i + 1 := Nat.le_of_dvd (Nat.succ_pos i) hib
    nlinarith
  · intro k hk
    have haZ : (0 : ℤ) < (a : ℤ) := by omega
    have hbez : (1 : ℤ) = (a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b := by
      have h := Nat.gcd_eq_gcd_ab a b
      rw [hcop.gcd_eq_one] at h
      simpa using h
    let r : ℤ := ((k : ℤ) * Nat.gcdB a b) % (a : ℤ)
    have hr0 : 0 ≤ r := Int.emod_nonneg _ haZ.ne'
    have hra : r < (a : ℤ) := Int.emod_lt_of_pos _ haZ
    let j : ℕ := r.toNat
    have hj : (j : ℤ) = r := Int.toNat_of_nonneg hr0
    have hja : j < a := by omega
    have hdvd : (a : ℤ) ∣ (k : ℤ) - (j : ℤ) * (b : ℤ) := by
      have hq : r + (a : ℤ) * (((k : ℤ) * Nat.gcdB a b) / (a : ℤ)) = (k : ℤ) * Nat.gcdB a b :=
        Int.emod_add_mul_ediv ((k : ℤ) * Nat.gcdB a b) (a : ℤ)
      refine ⟨(k : ℤ) * Nat.gcdA a b + (b : ℤ) * (((k : ℤ) * Nat.gcdB a b) / (a : ℤ)), ?_⟩
      rw [hj]
      linear_combination (k : ℤ) * hbez - (b : ℤ) * hq
    obtain ⟨iZ, hiZ⟩ := hdvd
    have hge : -(a : ℤ) < (k : ℤ) - (j : ℤ) * (b : ℤ) := by
      have hjb : (j : ℤ) * (b : ℤ) ≤ ((a : ℤ) - 1) * (b : ℤ) := by
        nlinarith
      have hkZ : (a : ℤ) * (b : ℤ) - (a : ℤ) - (b : ℤ) < (k : ℤ) := by
        zify [hab] at hk
        omega
      linarith
    have hi0 : 0 ≤ iZ := by
      by_contra hneg
      have hle : iZ ≤ -1 := by omega
      have : (a : ℤ) * iZ ≤ -(a : ℤ) := by nlinarith
      linarith
    refine ⟨iZ.toNat, j, ?_⟩
    have hi : (iZ.toNat : ℤ) = iZ := Int.toNat_of_nonneg hi0
    zify
    rw [hi]
    linarith
