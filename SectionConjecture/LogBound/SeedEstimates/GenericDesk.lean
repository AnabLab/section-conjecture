module

public import SectionConjecture.LogBound.SeedEstimates.PrincipalDesks
import Mathlib.RingTheory.Localization.Integral

/-!
# The fraction field at a generic mark

For step 4 of #2721, trperiod 1129–1155. Use the image of the
fraction field in the given complex marking. Refinement inside that
field preserves the fraction-field hypothesis of `principal.value`.
-/

set_option autoImplicit false

public noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.principal

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems

/-- A generically anchored base can be used as the original desk, with
the same marking and exactly its own fraction field in the complex numbers. -/
theorem of_generic (H : Hall) (h : Function.Injective H.a) :
    ∃ (K : IntermediateField ℚ ℂ) (D : Desk K), D.toHall = H ∧
      (letI := D.val.toAlgebra; IsFractionRing D.A K) := by
  have hi : Function.Injective H.a.toRingHom := h
  let f : FractionRing H.A →+* ℂ := IsFractionRing.lift hi
  have hf (x : H.A) : f (algebraMap H.A (FractionRing H.A) x) = H.a x :=
    IsFractionRing.lift_algebraMap hi x
  let K : IntermediateField ℚ ℂ := f.fieldRange.toIntermediateField
    (fun q => by rw [eq_ratCast]; exact ⟨_, map_ratCast f q⟩)
  let v : H.A →+* K := H.a.toRingHom.codRestrict K fun x => ⟨_, hf x⟩
  have hv : Function.Injective v := fun _ _ e => h (congrArg Subtype.val e)
  let := v.toAlgebra
  have : FaithfulSMul H.A K := (faithfulSMul_iff_algebraMap_injective _ _).mpr hv
  have frac : IsFractionRing H.A K := by
    apply IsFractionRing.of_field
    intro y
    obtain ⟨z, hz⟩ : ∃ z, f z = (y : ℂ) := y.property
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective H.A z
    refine ⟨a, b, Subtype.ext ?_⟩
    change (y : ℂ) = H.a a / H.a b
    rw [← hz, map_div₀, hf, hf]
  have alg : Algebra.IsAlgebraic H.A K :=
    IsFractionRing.comap_isAlgebraic_iff.mpr (inferInstance : Algebra.IsAlgebraic K K)
  exact ⟨K, ⟨H, v, hv, fun _ => rfl, alg⟩, rfl, frac⟩

/-- A refinement in the same field still has that fraction field. -/
theorem fraction_field {K : IntermediateField ℚ ℂ} {D E : Desk K}
    (hK : letI := D.val.toAlgebra; IsFractionRing D.A K) (i : D ≤ E) :
    letI := E.val.toAlgebra; IsFractionRing E.A K := by
  let := D.val.toAlgebra
  have : IsFractionRing D.A K := hK
  let := E.val.toAlgebra
  have : FaithfulSMul E.A K := (faithfulSMul_iff_algebraMap_injective _ _).mpr E.inj
  apply IsFractionRing.of_field
  intro y
  obtain ⟨a, b, _, e⟩ := IsFractionRing.div_surjective D.A y
  refine ⟨(Desk.arrow i).ψ a, (Desk.arrow i).ψ b, ?_⟩
  change y = E.val _ / E.val _
  rw [Desk.arrow_val, Desk.arrow_val]
  exact e.symm

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.principal

end
