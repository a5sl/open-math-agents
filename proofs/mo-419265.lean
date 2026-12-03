import OMAStatements.S_mo_419265

open OMA.S_mo_419265 Coalgebra
open scoped BigOperators

private lemma counit_adj {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] (h a : H) :
    counit (R := k) (adj (k := k) h a) = counit (R := k) a * counit (R := k) h := by
  unfold adj
  set r := Repr.arbitrary k h
  rw [map_sum]
  have h1 : ∀ i ∈ r.index,
      counit (R := k) (r.left i * a * HopfAlgebra.antipode k (r.right i)) =
        counit (R := k) a * (counit (R := k) (r.left i) * counit (R := k) (r.right i)) := by
    intro i _
    simp only [Bialgebra.counit_mul, HopfAlgebra.counit_antipode]
    ring
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
  congr 1
  have h2 := congrArg (counit (R := k)) (Coalgebra.sum_counit_smul (R := k) r)
  simp only [map_sum, map_smul, smul_eq_mul] at h2
  exact h2

theorem OMA.solution : type_of% @OMA.S_mo_419265.main := by
  intro k H _ _ _ A _ stable
  constructor
  · intro hact
    let p : A →ₐ[k] Module.End k H :=
      (Algebra.ofId k (Module.End k H)).comp ((Bialgebra.counitAlgHom k H).comp A.val)
    let q : H →ₐ[k] Module.End k H := Algebra.lmul k H
    have hcompat : ∀ (h : H) (a : A) (v : H), q h (p a v) =
        ∑ i ∈ (Repr.arbitrary k h).index,
          p ⟨_, stable ((Repr.arbitrary k h).left i) a⟩
            (q ((Repr.arbitrary k h).right i) v) := by
      intro h a v
      set r := Repr.arbitrary k h
      have hterm : ∀ i ∈ r.index,
          p ⟨_, stable (r.left i) a⟩ (q (r.right i) v) =
            counit (R := k) (a : H) • ((counit (R := k) (r.left i) • r.right i) * v) := by
        intro i _
        change counit (R := k) (adj (k := k) (r.left i) (a : H)) • (r.right i * v) = _
        rw [counit_adj, mul_smul, smul_mul_assoc]
      rw [Finset.sum_congr rfl hterm, ← Finset.smul_sum, ← Finset.sum_mul,
        Coalgebra.sum_counit_smul (R := k) r]
      change h * (counit (R := k) (a : H) • v) = counit (R := k) (a : H) • (h * v)
      rw [mul_smul_comm]
    have heq := hact H p q hcompat
    rw [eq_bot_iff]
    intro x hx
    have hx1 := congrArg (fun f : Module.End k H => f 1) (heq ⟨x, hx⟩)
    change counit (R := k) x • (1 : H) = x * 1 at hx1
    rw [mul_one, ← Algebra.algebraMap_eq_smul_one] at hx1
    rw [← hx1]
    exact Algebra.mem_bot.mpr ⟨counit (R := k) x, rfl⟩
  · intro hbot V _ _ p q _ a
    have hmem : (a : H) ∈ (⊥ : Subalgebra k H) := hbot ▸ a.2
    obtain ⟨c, hc⟩ := Algebra.mem_bot.mp hmem
    have ha : a = algebraMap k A c := Subtype.ext hc.symm
    rw [← hc, AlgHom.commutes, ha, AlgHom.commutes]
