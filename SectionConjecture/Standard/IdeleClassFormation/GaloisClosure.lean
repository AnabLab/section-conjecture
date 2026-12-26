import SectionConjecture.PartI.CyclotomicGalS
import SectionConjecture.Standard.InertiaNorm
import SectionConjecture.Standard.PadicRankExtension
import OAI.NumberTheory.Transcendence.Arith.Galois

/-!
# The ramification quotient under a change of algebraic closure

Conjugation carries the inertia subgroup of a valuation subring to that
of the transported subring, which has the same residue characteristic.
Consequently it identifies the closed normal subgroups defining G_S.
-/

noncomputable section

namespace SectionConjecture.Standard

open PartI OAI.NumberTheory.Transcendence

variable {K A B : Type} [Field K] [Field A] [Field B] [Algebra K A] [Algebra K B]
  [Algebra.IsAlgebraic K A] [Algebra.IsAlgebraic K B]
  (e : A ≃ₐ[K] B) (S : Set ℕ)

omit [Algebra.IsAlgebraic K B] in
private theorem continuous_autCongr : Continuous e.autCongr := by
  refine continuous_krull_iff.mpr fun x _ σ ↦ ?_
  filter_upwards [eventually_krull_apply_eq
    (Algebra.IsAlgebraic.isAlgebraic (R := K) (e.symm x)) σ] with τ h
  exact congrArg e h

omit [Algebra.IsAlgebraic K A] [Algebra.IsAlgebraic K B] in
private theorem autCongr_inertiaOutside {σ : Gal(A/K)} (hσ : σ ∈ inertiaOutside K A S) :
    e.autCongr σ ∈ inertiaOutside K B S := by
  obtain ⟨W, hW, τ, hτ, rfl⟩ := hσ
  let := e.symm.toRingHom.toAlgebra
  let W' := W.comap (algebraMap B A)
  refine ⟨W', ?_, ?_⟩
  · unfold W'
    rwa [ringChar_residueField_comap]
  apply mem_inertiaSubgroup_map_iff.mpr
  obtain ⟨hmem, hval⟩ := mem_inertiaSubgroup_map_iff.mp
    (show τ.val ∈ (W.inertiaSubgroup K).map (W.decompositionSubgroup K).subtype from
      ⟨τ, hτ, rfl⟩)
  have he (x : B) : algebraMap B A (e.autCongr τ.val x) = τ.val (algebraMap B A x) :=
    e.symm_apply_apply _
  constructor
  · intro x
    change algebraMap B A (e.autCongr τ.val x) ∈ W ↔ algebraMap B A x ∈ W
    rw [he, hmem]
  · intro x hx
    have h := valuation_algebraMap_lt_iff (show W.comap (algebraMap B A) = W' from rfl)
      (e.autCongr τ.val x - x) 1
    rw [map_one, map_one, map_one, map_sub, he] at h
    exact h.mp (hval _ hx)

omit [Algebra.IsAlgebraic K B] in
private theorem autCongr_ramKernel_le :
    ramKernel K A S ≤ (ramKernel K B S).comap e.autCongr.toMonoidHom := by
  apply Subgroup.topologicalClosure_minimal _ _
    ((Subgroup.isClosed_topologicalClosure _).preimage (continuous_autCongr e))
  apply Subgroup.normalClosure_le_normal
  intro σ hσ
  exact Subgroup.le_topologicalClosure _
    (Subgroup.subset_normalClosure (autCongr_inertiaOutside e S hσ))

/-- Conjugation identifies the two ramification kernels. -/
theorem map_ramKernel_autCongr :
    (ramKernel K A S).map e.autCongr.toMonoidHom = ramKernel K B S := by
  refine le_antisymm (Subgroup.map_le_iff_le_comap.mpr (autCongr_ramKernel_le e S)) ?_
  exact fun σ hσ ↦ ⟨e.autCongr.symm σ, autCongr_ramKernel_le e.symm S hσ,
    e.autCongr.apply_symm_apply _⟩

/-- The isomorphism on G_S induced by an isomorphism of closures. -/
def galSEquiv : GalS K A S ≃ₜ* GalS K B S where
  toMulEquiv := QuotientGroup.congr _ _ e.autCongr (map_ramKernel_autCongr e S)
  continuous_toFun := (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr
    (QuotientGroup.continuous_mk.comp (continuous_autCongr e))
  continuous_invFun := (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr
    (QuotientGroup.continuous_mk.comp (continuous_autCongr e.symm))

/-- On representatives the isomorphism is conjugation. -/
theorem galSEquiv_mk (σ : Gal(A/K)) :
    galSEquiv e S (QuotientGroup.mk σ) = QuotientGroup.mk (e.autCongr σ) := rfl

end SectionConjecture.Standard
