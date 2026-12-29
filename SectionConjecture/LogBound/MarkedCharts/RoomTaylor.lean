import SectionConjecture.LogBound.MarkedCharts.Mixed

/-!
# Convergence of the Taylor expansion of an étale chart

The Taylor expansion `U.taylor q` of the chart of a `Bottom` at an algebraic centre `q`
(`MarkedCharts/Coords.lean`) has algebraic coefficients. After a complex embedding of the
algebraic numbers, the expansion of every chart function has coefficients bounded geometrically
in the total degree. This is step P1a of H9 (issue #3229), for the room evaluations of #2885.

The closure properties of the convergent power series (constants, variables, sums, products) and
their stability under étale extensions are hypotheses of the theorem. The proof checks the bound
on the polynomials in the coordinates, which go to polynomials in the shifted variables, and then
applies the étale hypothesis to the chart, which is étale over its coordinates.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.MarkedCharts.Convergence

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open VolumeComparison

variable {S : Bottom} {U : Coords S}

/-- The Taylor expansion of the chart at a centre converges. -/
theorem convergent_taylor (q : S.A →+* qbar) (σ₀ : qbar →+* ℂ)
    (hC : ∀ c : ℂ, (∃ C ρ : ℝ, 0 < ρ ∧ ∀ n,
        ‖MvPowerSeries.coeff n (MvPowerSeries.C c : MvPowerSeries U.V ℂ)‖ ≤
          C * ρ ^ Finsupp.degree n))
    (hX : ∀ i : U.V, (∃ C ρ : ℝ, 0 < ρ ∧ ∀ n,
        ‖MvPowerSeries.coeff n (MvPowerSeries.X i : MvPowerSeries U.V ℂ)‖ ≤
          C * ρ ^ Finsupp.degree n))
    (hadd : ∀ {f g : MvPowerSeries U.V ℂ},
      (∃ C ρ : ℝ, 0 < ρ ∧ ∀ n, ‖MvPowerSeries.coeff n f‖ ≤ C * ρ ^ Finsupp.degree n) →
      (∃ C ρ : ℝ, 0 < ρ ∧ ∀ n,
        ‖MvPowerSeries.coeff n g‖ ≤ C * ρ ^ Finsupp.degree n) →
      (∃ C ρ : ℝ, 0 < ρ ∧ ∀ n,
        ‖MvPowerSeries.coeff n (f + g)‖ ≤ C * ρ ^ Finsupp.degree n))
    (hmul : ∀ {f g : MvPowerSeries U.V ℂ},
      (∃ C ρ : ℝ, 0 < ρ ∧ ∀ n, ‖MvPowerSeries.coeff n f‖ ≤ C * ρ ^ Finsupp.degree n) →
      (∃ C ρ : ℝ, 0 < ρ ∧ ∀ n,
        ‖MvPowerSeries.coeff n g‖ ≤ C * ρ ^ Finsupp.degree n) →
      (∃ C ρ : ℝ, 0 < ρ ∧ ∀ n,
        ‖MvPowerSeries.coeff n (f * g)‖ ≤ C * ρ ^ Finsupp.degree n))
    (hetale : ∀ {R B : Type} [CommRing R] [CommRing B] [Algebra R B] [Algebra.Etale R B]
      (φ : B →+* MvPowerSeries U.V ℂ),
      (∀ a : R, (∃ C ρ : ℝ, 0 < ρ ∧ ∀ n,
        ‖MvPowerSeries.coeff n (φ (algebraMap R B a))‖ ≤ C * ρ ^ Finsupp.degree n)) →
      ∀ b : B, (∃ C ρ : ℝ, 0 < ρ ∧ ∀ n,
        ‖MvPowerSeries.coeff n (φ b)‖ ≤ C * ρ ^ Finsupp.degree n))
    (a : S.A) :
    (∃ C ρ : ℝ, 0 < ρ ∧ ∀ n,
        ‖MvPowerSeries.coeff n (MvPowerSeries.map σ₀ (U.taylor q a))‖ ≤
          C * ρ ^ Finsupp.degree n) := by
  let _ := (MvPolynomial.aeval (R := ℚ) U.u).toRingHom.toAlgebra
  have : Algebra.Etale (MvPolynomial U.V ℚ) S.A := U.etale
  refine hetale (R := MvPolynomial U.V ℚ) ((MvPowerSeries.map σ₀).comp (U.taylor q))
    (fun p => ?_) a
  have hp : U.taylor q (algebraMap (MvPolynomial U.V ℚ) S.A p) = U.base q p :=
    RingHom.congr_fun (U.comp_aeval (U.isTaylor_taylor q)) p
  rw [RingHom.comp_apply, hp]
  clear hp
  induction p using MvPolynomial.induction_on with
  | C r => simpa [Coords.base] using hC (σ₀ (algebraMap ℚ qbar r))
  | add p p' ih ih' =>
    rw [map_add, map_add]
    exact hadd ih ih'
  | mul_X p i ih =>
    rw [map_mul, map_mul]
    refine hmul ih ?_
    have hi : MvPowerSeries.map σ₀ (U.base q (MvPolynomial.X i)) =
        MvPowerSeries.C (σ₀ (q (U.u i))) + MvPowerSeries.X i := by
      simp [Coords.base]
    rw [hi]
    exact hadd (hC _) (hX i)

end SectionConjecture.LogBound.MarkedCharts.Convergence
