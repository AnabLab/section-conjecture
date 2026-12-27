import SectionConjecture.LogBound.SeedCategory.DetectorPair
import SectionConjecture.LogBound.SeedCategory.FaceFormula

/-!
# Lifting a formal line to the actual principal open

The face denominator is already a unit at the centre. Its entire
power series is therefore a unit for any slope, including zero.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Detector

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Transport Period GrowthBounds SeedCategory GenericArcs PowerSeries
open scoped Classical PowerSeries LaurentSeries

private theorem exists_line {E : IntermediateField ℚ ℂ} {I R : Type} [CommRing R]
    (D : Plain E I) (F : D.A →+* R) (u : I → R) :
    ∃ τ : D.A →+* R⟦X⟧, constantCoeff.comp τ = F ∧
      (∀ b : E, τ (algebraMap E D.A b) = C (F (algebraMap E D.A b))) ∧
      ∀ i, τ (D.X i) = C (F (D.X i)) + X * C (u i) := by
  let t := MvPolynomial.eval₂Hom (C.comp (FaceFormula.coeff F))
    (fun i => C (F (D.X i)) + X * C (u i))
  have ht (p : MvPolynomial I E) : constantCoeff (t p) = F (D.alg p) := by
    rw [← FaceFormula.eval_alg]
    change constantCoeff (MvPolynomial.eval₂ _ _ _) = _
    rw [MvPolynomial.eval₂_comp_left]
    congr 1
    · ext b
      simp
  have hu : IsUnit (t D.poly) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ht]
    exact D.unit.map F
  let τ : D.A →+* R⟦X⟧ := IsLocalization.Away.lift _ hu
  have he (p : MvPolynomial I E) : τ (D.alg p) = t p :=
    IsLocalization.Away.lift_eq D.poly hu p
  refine ⟨τ, ?_, ?_, ?_⟩
  · apply IsLocalization.ringHom_ext (Submonoid.powers D.poly)
    refine RingHom.ext fun p => ?_
    change constantCoeff (τ (D.alg p)) = F (D.alg p)
    rw [he, ht]
  · intro b
    rw [← D.alg.commutes b]
    change τ (D.alg (MvPolynomial.C b)) = C (F (D.alg (MvPolynomial.C b)))
    rw [he, show D.alg (MvPolynomial.C b) = algebraMap E D.A b from D.alg.commutes b]
    exact MvPolynomial.eval₂Hom_C _ _ _
  · intro i
    rw [Plain.X, he]
    exact MvPolynomial.eval₂Hom_X' _ _ _

variable [Tangent.Current] {X : SystemData} {n : FI} {Y : HodgeEstimate n}
    {H : Hall} (w : DetectorData X Y) (f : Pass H X.X.H)

theorem ray (a : Y.ι) (c : H.A) : Nonempty (Ray w f a c) := by
  obtain ⟨τ, h, hE, hX⟩ := exists_line Y.B.face (f.ψ.comp w.j.ψ) (Pi.single a c)
  refine ⟨τ, h, hE, ?_, ?_⟩
  · simpa using hX a
  · intro i hi
    simpa [Pi.single_eq_of_ne hi] using hX i

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Detector
