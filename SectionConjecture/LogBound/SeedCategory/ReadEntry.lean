import SectionConjecture.LogBound.SeedCategory.ReturnChart

/-!
# Read the chart fractions by the ordinary constant-field basis

The reference lift fixes one rational basis of the field of the
ordinary detector. Apply the finite polynomial evaluation theorem
to each numerator and denominator at the given internal mark.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedCategory.GenericArcs

open Matrix
open scoped Classical PowerSeries LaurentSeries
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open OAI.AlgebraicGeometry.ZilberPink FlagGeneration GeometricDetection
open HodgeMetric Availability Pivot Transport Period Nonstandard

/-- Evaluation on standard polynomials once the rational basis is fixed. -/
def BasisEvaluation (I : Type) (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E] : Prop :=
  ∀ q : MvPolynomial I E, ∀ᵂ M, ∀ [BaseArith M] (χ : E →+* ★ℂ) (x : ★(I → ℂ)),
    (∀ b, χ (Module.finBasis ℚ E b) = ☆(algebraMap E ℂ (Module.finBasis ℚ E b))) →
    q.eval₂ χ (fun i => ☆(x i)) = ☆(q.eval₂ (algebraMap E ℂ) x)

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {I J R : Type} [Finite I] [CommRing R] {D : Plain E I} {A : Matrix J J D.A}

theorem FaceFormula.entry (q : FaceFormula D A) (hv : BasisEvaluation I E)
    (f : D.A →+* R) (a b : J) :
    ∀ᵂ M, ∀ (ρ : R →+* ★ℂ) (z : ★D.H.Mark) (x : ★(I → ℂ)),
      (∀ k, ρ (FaceFormula.coeff f (Module.finBasis ℚ E k)) =
        ☆(algebraMap E ℂ (Module.finBasis ℚ E k))) →
      ☆(x = D.coord (D.H.loc z)) →
      let y := fun i => ☆(x i)
      ((q.den a b).map (FaceFormula.coeff f)).eval₂ ρ y ≠ 0 ∧
        ☆(D.H.eval z (A a b)) * ((q.den a b).map (FaceFormula.coeff f)).eval₂ ρ y =
          ((q.num a b).map (FaceFormula.coeff f)).eval₂ ρ y := by
  eventually M =>
  intro ρ z x h hx y
  rw [MvPolynomial.eval₂_map, MvPolynomial.eval₂_map]
  rw [‡(hv (q.den a b)) _ x h, ‡(hv (q.num a b)) _ x h]
  transfer [hx]
  subst x
  have e : FaceFormula.coeff (D.H.eval z) = algebraMap E ℂ :=
    RingHom.ext fun k => (D.H.loc z).commutes k
  have hs := q.specializes (D.H.eval z) a b
  rw [e] at hs
  exact ⟨hs.1.ne_zero, hs.2⟩

end SectionConjecture.LogBound.SeedCategory.GenericArcs
