import Mathlib.Algebra.Algebra.Rat
import Mathlib.Basic.Complex.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.MvPowerSeries.Basic

/-!
# Algebraic independence of the translated formal coordinates

Translation is inverted in the polynomial ring. Only after that step
do we include the polynomials into the formal power series.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PeriodFlags

open MvPolynomial

/-- Translating every polynomial variable by a scalar has a left inverse. -/
private theorem independent_poly_shift {σ R : Type*} [CommRing R] (y : σ → R) :
    AlgebraicIndependent R (fun j : σ => C (y j) + X j) := by
  let f : MvPolynomial σ R →ₐ[R] MvPolynomial σ R := aeval fun j => C (y j) + X j
  let g : MvPolynomial σ R →ₐ[R] MvPolynomial σ R := aeval fun j => -C (y j) + X j
  have cancel : g.comp f = AlgHom.id R (MvPolynomial σ R) := by
    apply MvPolynomial.algHom_ext
    intro j
    simp only [AlgHom.comp_apply, f, g, aeval_X, map_add, aeval_C,
      MvPolynomial.algebraMap_eq, add_neg_cancel_left, AlgHom.id_apply]
  have left : Function.LeftInverse g f := fun p => AlgHom.congr_fun cancel p
  exact left.injective

variable {σ R : Type*} [CommRing R]

private def seriesInclusion : MvPolynomial σ R →ₐ[R] MvPowerSeries σ R :=
  ⟨coeToMvPowerSeries.ringHom, fun r => coe_C r⟩

private theorem seriesInclusion_injective :
    Function.Injective (seriesInclusion (σ := σ) (R := R)) :=
  MvPolynomial.coe_injective σ R

private theorem seriesInclusion_shift (y : σ → R) :
    seriesInclusion ∘ (fun j => C (y j) + X j) =
      (fun j => MvPowerSeries.C (y j) + MvPowerSeries.X j) := by
  funext j
  rw [Function.comp_apply, map_add]
  exact congrArg₂ (· + ·) (coe_C (y j)) (coe_X j)

set_option maxHeartbeats 400000 in
/-- Translation by any family of constants preserves algebraic independence
of the formal coordinates over the coefficient ring. -/
theorem algebraicIndependent_shifted_X (y : σ → R) :
    AlgebraicIndependent R (fun j : σ => MvPowerSeries.C (y j) + MvPowerSeries.X j) := by
  rw [← seriesInclusion_shift]
  exact (independent_poly_shift y).map' seriesInclusion_injective

/-- The complex Taylor coordinates are algebraically independent over ℚ. -/
theorem algebraicIndependent_shifted_coordinates {h : ℕ} (y : Fin h → ℂ) :
    AlgebraicIndependent ℚ
      (fun j : Fin h => MvPowerSeries.C (y j) + MvPowerSeries.X j) :=
  (algebraicIndependent_shifted_X y).restrictScalars (algebraMap ℚ ℂ).injective

end SectionConjecture.LogBound.PeriodFlags
