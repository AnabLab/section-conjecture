import SectionConjecture.LogBound.JointPlan.Centres.AdaptedCuts

/-!
# Transfer the filtered restriction to one marked basis

For #2720 and #3672, doubt 5. The source is the adjusted lattice of
#3894. The marking is a basis for that whole lattice. The target
coordinates of the read map must stay fixed.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres

open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows
open OAI.AlgebraicGeometry.ZilberPink Nonstandard Grid ValuedLattice
open scoped Alphabet
open MarkedWires

/-- Write a restriction in a prescribed integral marking, carrying the
readout and the saturated cuts in the quotient in the same coordinates. -/
theorem Restriction.in_marking {M : Type} [AddCommGroup M] {W : FI} {h d R : ℕ}
    (U : Submodule ℤ M) (read : U →ₗ[ℤ] (Request h d ⊕ Coeff h d R → ℤ))
    (onto : Function.Surjective read)
    (F : ℝ → Submodule ℤ M)
    (C : ℝ → Submodule ℤ (Request h d ⊕ Coeff h d R → ℤ))
    (sat : Module.IsTorsionFree ℤ (M ⧸ U))
    (pure_cut : ∀ t, Module.IsTorsionFree ℤ ((M ⧸ U) ⧸ ((F t).map U.mkQ)))
    (exact_cut : ∀ t, ((F t).comap U.subtype).map read = C t)
    (b : M ≃ₗ[ℤ] (W.α → ℤ)) (T : ℝ → Submodule ℤ (W.α → ℤ))
    (adapt : ∀ t, (F t).map b.toLinearMap = T t) :
    ∃ a : Restriction W h d R,
      a.U = U.map b.toLinearMap ∧
      (∀ x : U, ∃ y : a.U, y.val = b x.val ∧ a.read y = read x) ∧
      (∀ t, ((T t).comap a.U.subtype).map a.read = C t) ∧
      (∀ t, Module.IsTorsionFree ℤ (((W.α → ℤ) ⧸ a.U) ⧸ ((T t).map a.U.mkQ))) := by
  -- The marking identifies the two quotients by the sublattice.
  let q : (M ⧸ U) ≃ₗ[ℤ] (W.α → ℤ) ⧸ U.map b.toLinearMap :=
    Submodule.Quotient.equiv U _ b rfl
  have sat' : Module.IsTorsionFree ℤ ((W.α → ℤ) ⧸ U.map b.toLinearMap) :=
    Function.Injective.moduleIsTorsionFree q.symm q.symm.injective (map_smul q.symm)
  refine ⟨⟨U.map b.toLinearMap, sat', read.comp (b.submoduleMap U).symm.toLinearMap,
    onto.comp (b.submoduleMap U).symm.surjective⟩, rfl, fun x => ⟨b.submoduleMap U x, rfl, ?_⟩,
    fun t => ?_, fun t => ?_⟩
  · show read ((b.submoduleMap U).symm (b.submoduleMap U x)) = read x
    rw [LinearEquiv.symm_apply_apply]
  · -- Transport a witness of the filtered image in either direction.
    rw [← exact_cut t]
    have mem (y : U.map b.toLinearMap) :
        y.val ∈ T t ↔ ((b.submoduleMap U).symm y).val ∈ F t := by
      rw [← adapt t, Submodule.mem_map_equiv, LinearEquiv.submoduleMap_symm_apply]
    ext z
    simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.subtype_apply]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(b.submoduleMap U).symm y, (mem y).mp hy, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨b.submoduleMap U x, (mem _).mpr ?_, ?_⟩
      · rwa [LinearEquiv.symm_apply_apply]
      · show read ((b.submoduleMap U).symm (b.submoduleMap U x)) = read x
        rw [LinearEquiv.symm_apply_apply]
  · -- The quotient equivalence carries the cut in the quotient to the marked cut.
    have hcomm : (q : (M ⧸ U) →ₗ[ℤ] _).comp U.mkQ =
        (U.map b.toLinearMap).mkQ.comp b.toLinearMap :=
      LinearMap.ext fun _ => rfl
    have hq : ((F t).map U.mkQ).map (q : (M ⧸ U) →ₗ[ℤ] _) =
        (T t).map (U.map b.toLinearMap).mkQ := by
      rw [← Submodule.map_comp, hcomm, Submodule.map_comp, adapt t]
    let q₂ := Submodule.Quotient.equiv _ _ q hq
    have := pure_cut t
    exact Function.Injective.moduleIsTorsionFree q₂.symm q₂.symm.injective (map_smul q₂.symm)

end SectionConjecture.LogBound.JointPlan.Centres
