import SectionConjecture.LogBound.SeedCategory.PairedChart
import SectionConjecture.LogBound.SeedCategory.OrdinaryFuel
import SectionConjecture.LogBound.SeedCategory.FaceFormula

/-!
# A transport on the fixed chart is an ordinary input frame

For #2721. This gives the chart hypothesis for each ray of a paired input.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedCategory.Pivot

open scoped PowerSeries
open OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems.FormalFlags

variable {R I n : Type} [CommRing R] [Algebra ℚ R]
  [DecidableEq I] [Fintype n] [DecidableEq n]

theorem OrdinaryFuel.of_chart (η : I → R) (j : I) (s : R)
    (Pg Qg Pω Qω : Matrix n n (MvPolynomial I R)) (e : n → ℤ)
    (hQ : ∀ u v, IsUnit ((Qg u v).eval η) ∧ IsUnit ((Qω u v).eval η))
    (hM : IsUnit (Matrix.of fun u v => (Pg u v).eval η * Ring.inverse ((Qg u v).eval η))) :
    OrdinaryFuel (fun K _ ψ => (chartArc η j s Pg Qg Pω Qω e K ψ).F) := by
  obtain ⟨A, hA, ha⟩ := chartArc_matrix η j s Pg Qg Pω Qω e hQ hM
  refine ⟨hA.unit, e, ?_⟩
  intro K _ ψ
  obtain ⟨h₁, h₂⟩ := ha ψ
  change (chartArc η j s Pg Qg Pω Qω e K ψ).F = _
  unfold OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.FormalTransport.F
  rw [h₁, h₂]
  rfl

end SectionConjecture.LogBound.SeedCategory.Pivot

namespace SectionConjecture.LogBound.SeedCategory.Pivot

open Matrix
open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open SectionConjecture.LogBound.SeedCategory.GenericArcs

variable {E : IntermediateField ℚ ℂ} {I n R : Type} [Fintype n] [DecidableEq n]
  [DecidableEq I] [CommRing R] [Algebra ℚ R] {D : Plain E I}
  {G ω : Matrix n n D.A}

/-- Pull the face data into the common coefficient ring, then take a ray of
the prescribed slope. Both evaluations use the same map out of that ring. -/
def faceArc (a : FaceFormula D G) (b : FaceFormula D ω)
    (f : D.A →+* R) (j : I) (s : R) (e : n → ℤ) :=
  chartArc (f ∘ D.X) j s (a.num.map (MvPolynomial.map (FaceFormula.coeff f)))
    (a.den.map (MvPolynomial.map (FaceFormula.coeff f)))
    (b.num.map (MvPolynomial.map (FaceFormula.coeff f)))
    (b.den.map (MvPolynomial.map (FaceFormula.coeff f))) e

/-- It suffices to invert the determinant of the adapted frame on the face.
This is one condition before the choice of either slope. -/
theorem OrdinaryFuel.of_face (a : FaceFormula D G) (b : FaceFormula D ω)
    (f : D.A →+* R) (j : I) (s : R) (e : n → ℤ) (hu : IsUnit (G.map f)) :
    OrdinaryFuel (fun K _ ψ => (faceArc a b f j s e K ψ).F) := by
  unfold faceArc
  apply OrdinaryFuel.of_chart
  · exact fun u v => ⟨a.units_at f u v, b.units_at f u v⟩
  · rw [← a.matrix_at f] at hu
    exact hu

end SectionConjecture.LogBound.SeedCategory.Pivot
