import SectionConjecture.Standard.InvariantDivisorDescent
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Basis

/-!
# Hilbert's Theorem 90 for the general linear group, through a finite quotient

Let a group `G` act on a field `L`, and let `A : G → M_n(L)` satisfy `A (σ τ) = A σ · σ (A τ)` and
be trivial on a subgroup `H` of finite index which is the stabilizer of its field of invariants.
Then `A σ · σ W = W` for some `W ∈ GL_n(L)` (`exists_matrix_mul_map_eq_of_cocycle`). For `n = 1`
this is `exists_mul_map_eq_of_cocycle` (`Standard/InvariantDivisorDescent.lean`).
-/

noncomputable section

namespace SectionConjecture.Standard

open Matrix

/-- **Hilbert's Theorem 90 for `GL_n` through a finite quotient.** Let a group `G` act on a
field `L` by `ρ`, and let `H ≤ G` be a subgroup of finite index such that an element fixing every
`H`-invariant of `L` lies in `H`. Then a cocycle `A : G → M_n(L)`, `A (σ τ) = A σ · σ (A τ)`,
that is trivial on `H` is a coboundary: `A σ · σ W = W` for some `W ∈ GL_n(L)`.

The vectors `v` with `A σ · σ v = v` for all `σ` span `Lⁿ`, by Dedekind's independence of
characters: they contain `∑_{σ H} σ z · A σ · e_j` for all `H`-invariant `z` (J.-P. Serre, *Local
Fields*, Springer GTM 67, 1979, Chapter X, §1, Proposition 3). -/
theorem exists_matrix_mul_map_eq_of_cocycle {G L : Type*} [Group G] [Field L] {n : ℕ}
    (ρ : G → L ≃+* L) (hρ : ∀ σ τ x, ρ (σ * τ) x = ρ σ (ρ τ x)) (H : Subgroup G) [Finite (G ⧸ H)]
    (hH : ∀ σ, (∀ z : L, (∀ h ∈ H, ρ h z = z) → ρ σ z = z) → σ ∈ H)
    (A : G → Matrix (Fin n) (Fin n) L) (hA : ∀ σ τ, A (σ * τ) = A σ * (A τ).map (ρ σ))
    (hAH : ∀ h ∈ H, A h = 1) :
    ∃ W : GL (Fin n) L, ∀ σ, A σ * (W : Matrix (Fin n) (Fin n) L).map (ρ σ) = W := by
  classical
  have : Fintype (G ⧸ H) := Fintype.ofFinite _
  have hρ1 (x : L) : ρ 1 x = x := (ρ 1).injective (by rw [← hρ, one_mul])
  -- the semilinear action on column vectors
  let T (σ : G) (v : Fin n → L) : Fin n → L := A σ *ᵥ (ρ σ ∘ v)
  have hTadd (σ) (v w : Fin n → L) : T σ (v + w) = T σ v + T σ w := by
    simp only [T, ← mulVec_add]
    congr 1
    exact funext fun i ↦ map_add (ρ σ) _ _
  have hTsmul (σ) (a : L) (v : Fin n → L) : T σ (a • v) = ρ σ a • T σ v := by
    simp only [T, ← mulVec_smul]
    congr 1
    exact funext fun i ↦ map_mul (ρ σ) _ _
  have hTsum {ι : Type _} [Fintype ι] (σ) (v : ι → Fin n → L) :
      T σ (∑ i, v i) = ∑ i, T σ (v i) :=
    map_sum (AddMonoidHom.mk' (T σ) (hTadd σ)) v Finset.univ
  have hTmul (σ τ) (v : Fin n → L) : T (σ * τ) v = T σ (T τ v) := by
    simp only [T, hA, ← mulVec_mulVec]
    congr 1
    funext i
    simp only [mulVec, dotProduct, Function.comp_apply, map_sum, map_mul, Matrix.map_apply, hρ]
  have hTe (h : G) (hh : h ∈ H) (j : Fin n) : T h (Pi.single j 1) = Pi.single j 1 := by
    simp only [T, hAH h hh, one_mulVec]
    funext i
    simp only [Function.comp_apply, Pi.single_apply, apply_ite (ρ h), map_one, map_zero]
  let M : Submonoid L :=
    { carrier := {z | ∀ h ∈ H, ρ h z = z}
      mul_mem' := fun ha hb h hh ↦ by rw [map_mul, ha h hh, hb h hh]
      one_mem' := fun h _ ↦ map_one (ρ h) }
  let χ : G ⧸ H → (M →* L) := fun q ↦ ((ρ q.out : L ≃+* L) : L →* L).comp M.subtype
  have hχ : Function.Injective χ := by
    intro q q' hqq'
    rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q', QuotientGroup.eq]
    refine hH _ fun z hz ↦ ?_
    have h : ρ q.out z = ρ q'.out z := DFunLike.congr_fun hqq' ⟨z, hz⟩
    rw [hρ, ← h, ← hρ, inv_mul_cancel, hρ1]
  let S : Set (Fin n → L) := {v | ∀ σ, T σ v = v}
  have hS (z : M) (j : Fin n) : ∑ q : G ⧸ H, T q.out ((z : L) • Pi.single j 1) ∈ S := by
    intro σ
    rw [hTsum]
    refine Fintype.sum_equiv (MulAction.toPerm σ) _ _ fun q ↦ ?_
    rw [MulAction.toPerm_apply]
    have hq : (σ • q).out⁻¹ * (σ * q.out) ∈ H := by
      rw [← QuotientGroup.eq, QuotientGroup.out_eq', ← smul_eq_mul, ← MulAction.Quotient.smul_mk,
        QuotientGroup.out_eq']
    have hσq : σ * q.out = (σ • q).out * ((σ • q).out⁻¹ * (σ * q.out)) := by group
    rw [← hTmul, hσq, hTmul, hTsmul _ (z : L), hTe _ hq, z.2 _ hq]
  have hspan : ⊤ ≤ Submodule.span L S := by
    by_contra h
    obtain ⟨f, hf, hker⟩ := (Submodule.span L S).exists_le_ker_of_lt_top
      (lt_top_iff_ne_top.mpr fun h' ↦ h h'.ge)
    refine hf ((Pi.basisFun L (Fin n)).ext fun j ↦ ?_)
    have h0 := Fintype.linearIndependent_iff.mp ((linearIndependent_monoidHom M L).comp χ hχ)
      (fun q ↦ f (T q.out (Pi.single j 1))) (funext fun z ↦ by
        have h1 : f _ = 0 := hker (Submodule.subset_span (hS z j))
        simp only [map_sum, hTsmul, map_smul, smul_eq_mul] at h1
        simpa [χ, mul_comm] using h1) (QuotientGroup.mk 1)
    have h1 : (QuotientGroup.mk 1 : G ⧸ H).out ∈ H := by
      have h2 := QuotientGroup.eq.mp (QuotientGroup.out_eq' (QuotientGroup.mk 1 : G ⧸ H))
      simpa using H.inv_mem h2
    rw [hTe _ h1] at h0
    simpa using h0
  obtain ⟨ι, b, hb⟩ : ∃ (ι : Set (Fin n → L)) (b : Module.Basis ι L (Fin n → L)), ∀ i, b i ∈ S :=
    ⟨_, Module.Basis.ofSpan hspan, fun i ↦ Module.Basis.ofSpan_subset hspan ⟨i, rfl⟩⟩
  have : Finite ι := Module.Finite.finite_basis b
  have : Fintype ι := Fintype.ofFinite _
  let e := (Fintype.equivFinOfCardEq ((Module.finrank_eq_card_basis b).symm.trans
    (Module.finrank_fin_fun L)))
  let b' := b.reindex e
  have hb' (j) : b' j ∈ S := by
    rw [Module.Basis.reindex_apply]
    exact hb _
  have hdet : IsUnit ((Pi.basisFun L (Fin n)).toMatrix b').det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      (letI := (Pi.basisFun L (Fin n)).invertibleToMatrix b'; isUnit_of_invertible _)
  refine ⟨Matrix.GeneralLinearGroup.mk'' _ hdet, fun σ ↦ ?_⟩
  ext i j
  exact congrFun (hb' j σ) i

end SectionConjecture.Standard
