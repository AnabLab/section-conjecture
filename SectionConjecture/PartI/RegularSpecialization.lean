import Mathlib.RepresentationTheory.Continuous.TopRep
import Mathlib.NumberTheory.Padics.RingHoms
import SectionConjecture.PartI.IntegralMeasure

/-!
# Specialization of the left regular representation

This is the coefficient map in draft §5, Lemma 5.2 (`lem:approx`), before
tensoring with the lattice. Identify the group ring of a finite group with
the functions on that group, with the coefficientwise topology.
-/

noncomputable section

namespace SectionConjecture.PartI.Approximation

open TauCeti
open TauCeti.completedGroupAlgebra (of proj)

variable {G Γ : Type} [Group G] [TopologicalSpace G] [Group Γ] [TopologicalSpace Γ]
  [IsTopologicalGroup Γ] [CompactSpace Γ] (p : ℕ) [Fact p.Prime]
  (φ : G →ₜ* Γ) (U : OpenNormalSubgroup Γ)

/-- Left translation on the completed integral group algebra. -/
def completed : TopRep.{0} ℤ_[p] G :=
  TopRep.of (ContRepresentation.ofMonoidHom (V := completedGroupAlgebra ℤ_[p] Γ) {
    toFun g := {
      toFun := fun μ ↦ of ℤ_[p] Γ (φ g) * μ
      map_add' := fun _ _ ↦ mul_add _ _ _
      map_smul' := fun _ _ ↦ mul_smul_comm _ _ _
      cont := continuous_const.mul continuous_id }
    map_one' := by
      ext μ : 1
      change of ℤ_[p] Γ (φ 1) * μ = μ
      rw [map_one, map_one, one_mul]
    map_mul' := by
      intro g h
      ext μ : 1
      change of ℤ_[p] Γ (φ (g * h)) * μ = of ℤ_[p] Γ (φ g) * (of ℤ_[p] Γ (φ h) * μ)
      rw [map_mul, map_mul, mul_assoc] })

/-- Left translation on the coefficients of the rational group ring of `Γ/U`. -/
def finiteLevel : TopRep.{0} ℚ_[p] G :=
  TopRep.of (ContRepresentation.ofMonoidHom (V := (Γ ⧸ U.toSubgroup) → ℚ_[p]) {
    toFun g := {
      toFun := fun μ x ↦ μ ((φ g : Γ ⧸ U.toSubgroup)⁻¹ * x)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := continuous_pi fun _ ↦ continuous_apply _ }
    map_one' := by
      ext μ x
      change μ ((φ 1 : Γ ⧸ U.toSubgroup)⁻¹ * x) = μ x
      simp
    map_mul' := by
      intro g h
      ext μ x
      change μ ((φ (g * h) : Γ ⧸ U.toSubgroup)⁻¹ * x) =
        μ ((φ h : Γ ⧸ U.toSubgroup)⁻¹ * ((φ g : Γ ⧸ U.toSubgroup)⁻¹ * x))
      simp [mul_assoc] })

private def rationalProjection : completedGroupAlgebra ℤ_[p] Γ →SL[algebraMap ℤ_[p] ℚ_[p]]
    ((Γ ⧸ U.toSubgroup) → ℚ_[p]) where
  toFun μ x := algebraMap ℤ_[p] ℚ_[p] ((proj ℤ_[p] Γ U μ).coeff x)
  map_add' μ ν := by
    refine funext fun x ↦ ?_
    simp [MonoidAlgebra.coeff_add]
  map_smul' r μ := by
    refine funext fun x ↦ ?_
    simp [MonoidAlgebra.coeff_smul, smul_eq_mul]
  cont := continuous_pi fun x ↦
    (show Continuous (algebraMap ℤ_[p] ℚ_[p]) from continuous_subtype_val).comp (completedGroupAlgebra.continuous_coeff_proj ℤ_[p] Γ U x)

/-- Project to the finite quotient and include each coefficient into `ℚ_p`. -/
def specialize : completed p φ →SL[algebraMap ℤ_[p] ℚ_[p]] finiteLevel p φ U :=
  rationalProjection p U

/-- Projection commutes with the action through `φ`. -/
theorem specialize_equivariant (g : G) (μ : completed p φ) :
    specialize p φ U ((completed p φ).ρ g μ) =
      (finiteLevel p φ U).ρ g (specialize p φ U μ) := by
  change completedGroupAlgebra ℤ_[p] Γ at μ
  refine funext fun x ↦ ?_
  change algebraMap ℤ_[p] ℚ_[p] ((proj ℤ_[p] Γ U (of ℤ_[p] Γ (φ g) * μ)).coeff x) =
    algebraMap ℤ_[p] ℚ_[p] ((proj ℤ_[p] Γ U μ).coeff ((φ g : Γ ⧸ U.toSubgroup)⁻¹ * x))
  rw [IntegralMeasure.coeff_leftTranslate]

end SectionConjecture.PartI.Approximation
