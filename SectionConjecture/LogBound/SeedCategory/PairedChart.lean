import SectionConjecture.LogBound.SeedCategory.LeafColumns
import SectionConjecture.LogBound.SeedCategory.ChartSeries
import SectionConjecture.LogBound.SeedCategory.ArcMatrix

/-!
# The columns of a paired input on an ordinary chart

For #2721. Use the same evaluation of the coefficient ring for both
slopes and for the centre. The denominator and frame conditions are tests
at the centre. No genericity condition on the slopes is required.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedCategory.Pivot

open scoped PowerSeries
open OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems.FormalFlags
open OAI.AlgebraicGeometry.ZilberPink.FlagGeneration GeometricDetection
open SectionConjecture.LogBound.SeedCategory.GenericArcs

variable {R I n : Type} [CommRing R] [Algebra ℚ R]
  [DecidableEq I] [Fintype n] [DecidableEq n]

/-- Evaluate an ordinary chart at the prescribed point and slope. -/
def chartArc (η : I → R) (j : I) (s : R)
    (Pg Qg Pω Qω : Matrix n n (MvPolynomial I R)) (e : n → ℤ)
    (K : Type) [Field K] (ψ : R →+* K) : FormalTransport K n :=
  arcAt (ψ ∘ η) j (ψ s) (Pg.map (MvPolynomial.map ψ)) (Qg.map (MvPolynomial.map ψ))
    (Pω.map (MvPolynomial.map ψ)) (Qω.map (MvPolynomial.map ψ)) e

/-- The ordinary transport frame before any choice of scale or slope evaluation. -/
theorem chartArc_matrix (η : I → R) (j : I) (s : R)
    (Pg Qg Pω Qω : Matrix n n (MvPolynomial I R)) (e : n → ℤ)
    (hQ : ∀ u v, IsUnit ((Qg u v).eval η) ∧ IsUnit ((Qω u v).eval η))
    (hM : IsUnit (Matrix.of fun u v => (Pg u v).eval η * Ring.inverse ((Qg u v).eval η))) :
    ∃ A : Matrix n n R⟦X⟧, IsUnit A ∧
      ∀ {K : Type} [Field K] (ψ : R →+* K),
        (chartArc η j s Pg Qg Pω Qω e K ψ).M = A.map (PowerSeries.map ψ) ∧
        (chartArc η j s Pg Qg Pω Qω e K ψ).e = e := by
  obtain ⟨A, hA, ha⟩ := exists_arc_matrix
    (PowerSeries.C s • chartMatrix η (Pi.single j s) Pω Qω)
    (chartMatrix η (Pi.single j s) Pg Qg) e
    (chartMatrix_unit _ _ _ _ (fun u v => (hQ u v).1) hM)
  refine ⟨A, hA, fun {K} _ ψ => ⟨?_, rfl⟩⟩
  rw [chartArc, arcAt_map ψ η j s Pg Qg Pω Qω e hQ]
  exact ha ψ

/-- The paired-symbol input of Cert.measured. In particular t may be zero. -/
theorem HasColumns.of_chart (η : I → R) (j : I) (s t : R)
    (Pg Qg Pω Qω : Matrix n n (MvPolynomial I R)) (e : n → ℤ)
    (hQ : ∀ u v, IsUnit ((Qg u v).eval η) ∧ IsUnit ((Qω u v).eval η))
    (hM : IsUnit (Matrix.of fun u v => (Pg u v).eval η * Ring.inverse ((Qg u v).eval η)))
    (l : ℤ) :
    HasColumns (fun K _ ψ =>
      (chartArc η j s Pg Qg Pω Qω e K ψ).F.tensor
        (dualF (chartArc η j t Pg Qg Pω Qω e K ψ).F)) l := by
  obtain ⟨A, _, ha⟩ := chartArc_matrix η j s Pg Qg Pω Qω e hQ hM
  obtain ⟨B, hB, hb⟩ := chartArc_matrix η j t Pg Qg Pω Qω e hQ hM
  exact HasColumns.of_paired_arcs (chartArc η j s Pg Qg Pω Qω e)
    (chartArc η j t Pg Qg Pω Qω e) A B hB e e ha hb l

end SectionConjecture.LogBound.SeedCategory.Pivot
