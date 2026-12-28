import SectionConjecture.Standard.IdeleClassFormation.GaloisClosure

/-!
# The maximal extension unramified outside `S` over a larger base

If a field `F` lies in the maximal extension `K_S` of `K` inside `K̄` unramified outside `S`, then
`F_S ⊆ K_S` (`mem_fixedField_ramKernel_of_base`).
-/

namespace SectionConjecture.Standard

open PartI

variable {K F Kb : Type} [Field K] [Field F] [Field Kb] [Algebra K Kb] [Algebra F Kb] (S : Set ℕ)

/-- If an inertia element of `Gal(K̄/K)` outside `S` fixes the image of `F`, then it is an inertia
element of `Gal(K̄/F)` outside `S`. -/
theorem exists_mem_inertiaOutside_of_fixes {σ : Gal(Kb/K)} (hσ : σ ∈ inertiaOutside K Kb S)
    (hF : ∀ a : F, σ (algebraMap F Kb a) = algebraMap F Kb a) :
    ∃ σ' ∈ inertiaOutside F Kb S, ∀ x, σ' x = σ x := by
  obtain ⟨W, hW, τ, hτ, rfl⟩ := hσ
  have h1 := mem_inertiaSubgroup_map_iff.mp
    (show τ.val ∈ (W.inertiaSubgroup K).map (W.decompositionSubgroup K).subtype from
      ⟨τ, hτ, rfl⟩)
  let σ' : Gal(Kb/F) := { τ.val.toRingEquiv with commutes' := hF }
  obtain ⟨τ', hτ', h⟩ := mem_inertiaSubgroup_map_iff.mpr
    (show (∀ x, σ' x ∈ W ↔ x ∈ W) ∧ _ from h1)
  exact ⟨σ', ⟨W, hW, τ', hτ', h⟩, fun _ ↦ rfl⟩

/-- An element of `K̄` fixed by the inertia elements outside `S` is fixed by `ramKernel`. -/
theorem mem_fixedField_ramKernel_of_inertiaOutside [Algebra.IsAlgebraic K Kb] {x : Kb}
    (hx : ∀ g : Gal(Kb/K), ∀ σ ∈ inertiaOutside K Kb S, σ (g x) = g x) :
    x ∈ IntermediateField.fixedField (ramKernel K Kb S) := by
  rw [IntermediateField.mem_fixedField_iff]
  have : FiniteDimensional K (IntermediateField.adjoin K {x}) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  have h1 : ramKernel K Kb S ≤ (IntermediateField.adjoin K {x}).fixingSubgroup := by
    refine Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 ?_)
      (Subgroup.isClosed_of_isOpen _ (IntermediateField.fixingSubgroup_isOpen _))
    intro σ hσ
    obtain ⟨σ₀, hσ₀, hc⟩ := Group.mem_conjugatesOfSet_iff.1 hσ
    obtain ⟨g, rfl⟩ := isConj_iff.1 hc
    have h2 : (g * σ₀ * g⁻¹) x = x := by
      have h3 := hx g⁻¹ σ₀ hσ₀
      rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, h3, ← AlgEquiv.mul_apply, mul_inv_cancel]
      rfl
    have h3 : IntermediateField.adjoin K {x} ≤
        IntermediateField.fixedField (Subgroup.zpowers (g * σ₀ * g⁻¹)) := by
      rw [IntermediateField.adjoin_simple_le_iff, IntermediateField.mem_fixedField_iff]
      exact fun f hf ↦ (Subgroup.zpowers_le (H := MulAction.stabilizer Gal(Kb/K) x)).2 h2 hf
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun y hy ↦
      (IntermediateField.mem_fixedField_iff _ _).1 (h3 hy) _ (Subgroup.mem_zpowers _)
  exact fun σ hσ ↦ (IntermediateField.mem_fixingSubgroup_iff _ _).1 (h1 hσ) x
    (IntermediateField.mem_adjoin_simple_self K x)

/-- **Change of base.** If the image of `F` lies in `K_S`, then `F_S ⊆ K_S`. -/
theorem mem_fixedField_ramKernel_of_base [Algebra.IsAlgebraic K Kb]
    (hF : ∀ a : F, algebraMap F Kb a ∈ IntermediateField.fixedField (ramKernel K Kb S)) {x : Kb}
    (hx : ∀ g ∈ ramKernel F Kb S, g x = x) :
    x ∈ IntermediateField.fixedField (ramKernel K Kb S) := by
  refine mem_fixedField_ramKernel_of_inertiaOutside S fun g σ hσ ↦ ?_
  have h1 : g⁻¹ * σ * g ∈ inertiaOutside K Kb S := autCongr_inertiaOutside g⁻¹ S hσ
  have h2 (a : F) : (g⁻¹ * σ * g) (algebraMap F Kb a) = algebraMap F Kb a :=
    (IntermediateField.mem_fixedField_iff _ _).1 (hF a) _
      (Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure h1))
  obtain ⟨σ', hσ', h3⟩ := exists_mem_inertiaOutside_of_fixes S h1 h2
  have h4 := hx σ' (Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure hσ'))
  rw [h3, AlgEquiv.mul_apply, AlgEquiv.mul_apply] at h4
  have h5 := congrArg g h4
  rwa [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply] at h5

end SectionConjecture.Standard
