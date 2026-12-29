import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Simultaneous splitting of residue and de Rham coordinates
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Adjoint

open Matrix

/-- R reads the non-tree residues of n adjoints. On forms with zero
residues D is the comparison with the reduced cone, in its de Rham
coordinates. Its injectivity suffices to split both maps at once. -/
theorem residue_splitting {k G n c : Type} [Field k] [Fintype G] [Fintype n] [Fintype c]
    [DecidableEq G] [DecidableEq n]
    (R : Matrix G n k) (D : LinearMap.ker R.mulVecLin →ₗ[k] (c → k))
    (inj : Function.Injective D)
    (size : Fintype.card n = Fintype.card c + Fintype.card G) :
    ∃ (K : Matrix n c k) (T : Matrix c n k) (Z : Matrix n G k),
      (∀ v : LinearMap.ker R.mulVecLin, T *ᵥ v.val = D v) ∧ R * K = 0 ∧ R * Z = 1 ∧
      (∀ y, T *ᵥ (K *ᵥ y) = y) ∧ K * T + Z * R = 1 := by
  classical
  obtain ⟨T', hT'⟩ := LinearMap.exists_extend D
  have hT'v (v : LinearMap.ker R.mulVecLin) : T' v.val = D v := LinearMap.congr_fun hT' v
  have hΦ : Function.Injective (T'.prod R.mulVecLin) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have hmem : v ∈ LinearMap.ker R.mulVecLin := LinearMap.mem_ker.mpr (congrArg Prod.snd hv)
    have h0 : D ⟨v, hmem⟩ = D 0 := by
      rw [map_zero, ← hT'v]
      exact congrArg Prod.fst hv
    exact (Submodule.mk_eq_zero _ hmem).mp (inj h0)
  have hdim : Module.finrank k (n → k) = Module.finrank k ((c → k) × (G → k)) := by
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, size]
  obtain ⟨Ψ, hΦΨ, hΨΦ⟩ : ∃ Ψ : (c → k) × (G → k) →ₗ[k] (n → k),
      (∀ p, (T' (Ψ p), R *ᵥ Ψ p) = p) ∧ ∀ v, Ψ (T' v, R *ᵥ v) = v := by
    let e := (T'.prod R.mulVecLin).linearEquivOfInjective hΦ hdim
    exact ⟨e.symm.toLinearMap, e.apply_symm_apply, e.symm_apply_apply⟩
  obtain ⟨K, hK⟩ : ∃ K : Matrix n c k, ∀ y, K *ᵥ y = Ψ (y, 0) :=
    ⟨LinearMap.toMatrix' (Ψ ∘ₗ LinearMap.inl k _ _), fun y => LinearMap.toMatrix'_mulVec _ y⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : Matrix n G k, ∀ y, Z *ᵥ y = Ψ (0, y) :=
    ⟨LinearMap.toMatrix' (Ψ ∘ₗ LinearMap.inr k _ _), fun y => LinearMap.toMatrix'_mulVec _ y⟩
  obtain ⟨T, hT⟩ : ∃ T : Matrix c n k, ∀ v, T *ᵥ v = T' v :=
    ⟨LinearMap.toMatrix' T', LinearMap.toMatrix'_mulVec T'⟩
  refine ⟨K, T, Z, fun v => (hT _).trans (hT'v v), ?_, ?_, fun y => ?_, ?_⟩
  · refine Matrix.ext_of_mulVec_single fun i => ?_
    rw [← Matrix.mulVec_mulVec, hK, Matrix.zero_mulVec]
    exact congrArg Prod.snd (hΦΨ _)
  · refine Matrix.ext_of_mulVec_single fun i => ?_
    rw [← Matrix.mulVec_mulVec, hZ, Matrix.one_mulVec]
    exact congrArg Prod.snd (hΦΨ _)
  · rw [hK, hT]
    exact congrArg Prod.fst (hΦΨ _)
  · refine Matrix.ext_of_mulVec_single fun i => ?_
    rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hK, hZ, hT,
      ← map_add, Prod.mk_add_mk, add_zero, zero_add, hΨΦ, Matrix.one_mulVec]

end SectionConjecture.LogBound.PlaneAnchor.Adjoint
