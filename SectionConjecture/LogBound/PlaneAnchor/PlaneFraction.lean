import SectionConjecture.LogBound.PlaneAnchor.StripLocation
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PeriodSystem
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Regular functions on the punctured plane chart as fractions in time

The punctured plane chart is obtained from the polynomial ring over `S.A` in the time `X none` and
the free coefficients `X (some j)` by inverting first `F`, then the time. Hence a regular function
`a` on it satisfies `a * time ^ k * F ^ m = N` for a polynomial `N`. Reading `N` and `F ^ m` as
polynomials in the time gives a numerator `p` and a denominator `h` that serve all specializations
at once (`PlaneChart.face_fraction`). The constant coefficient of `h` is the restriction of
`F ^ m` to time zero, hence a unit over the whole face.

This is C2.12 of the plan on issue #2721 (issue #3648).
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Transport MvPolynomial
open Filter Topology
open scoped KaehlerDifferential

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι τ : Type} {S : AffineChart E} {z : ι → S.A} {F : MvPolynomial (Option τ) S.A}
    (P : PlaneChart S z F)

namespace PlaneFraction

/-- Evaluating a polynomial in the time and the free coefficients at the time `r` is the same as
specializing the coefficients of its expansion in the time and then evaluating at `r`. -/
lemma eval_map_optionEquivLeft {R σ : Type} [CommRing R] (s : MvPolynomial σ R →+* ℂ)
    (r : ℂ) (q : MvPolynomial (Option σ) R) :
    ((optionEquivLeft R σ q).map s).eval r =
      eval₂Hom (s.comp C) (splice (fun j => s (X j)) r) q := by
  suffices h : ((Polynomial.evalRingHom r).comp (Polynomial.mapRingHom s)).comp
      (optionEquivLeft R σ : MvPolynomial (Option σ) R →+* Polynomial (MvPolynomial σ R)) =
      eval₂Hom (s.comp C) (splice (fun j => s (X j)) r) from RingHom.congr_fun h q
  refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
  · simp [optionEquivLeft_C]
  · cases i <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some, splice]

/-- The constant coefficient of the expansion in the time is the restriction to time zero. -/
lemma coeff_zero_optionEquivLeft {R σ : Type} [CommRing R] (q : MvPolynomial (Option σ) R) :
    (optionEquivLeft R σ q).coeff 0 = aeval (R := R) (splice (X (σ := σ) (R := R)) 0) q := by
  suffices h : (Polynomial.constantCoeff.comp
      (optionEquivLeft R σ : MvPolynomial (Option σ) R →+* Polynomial (MvPolynomial σ R))) =
      (aeval (R := R) (splice (X (σ := σ) (R := R)) 0)).toRingHom from RingHom.congr_fun h q
  refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
  · simp [optionEquivLeft_C, algebraMap_eq]
  · cases i <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some, splice]

end PlaneFraction

/-- A fixed regular function on the punctured chart admits a rational
presentation in time with coefficients on the entire face. The power of
time and the denominator work simultaneously at every specialization. -/
theorem PlaneChart.face_fraction
    (hF : IsUnit (aeval (R := S.A) (splice (X (σ := τ) (R := S.A)) 0) F))
    (a : P.star.U.H.A) :
    ∃ (p h : Polynomial (MvPolynomial τ S.A)) (k : ℕ), IsUnit (h.coeff 0) ∧
      ∀ (s : MvPolynomial τ S.A →+* ℂ) (r : ℂ) (u : P.star.U.H.Pt),
        P.coords u = eval₂Hom (s.comp C) (splice (fun j => s (X j)) r) →
        (p.map s).eval r = r ^ k * (h.map s).eval r * u a := by
  obtain ⟨k, b, hb⟩ : ∃ (k : ℕ) (b : P.Y.A),
      a * P.star.loc.ψ (P.p (X none)) ^ k = P.star.loc.ψ b := by
    let := P.star.loc.ψ.toAlgebra
    have := P.star.inlet.away
    exact IsLocalization.Away.surj (P.p (X none)) a
  obtain ⟨m, N, hN⟩ : ∃ (m : ℕ) (N : MvPolynomial (Option τ) S.A), b * P.p F ^ m = P.p N := by
    let := P.p.toRingHom.toAlgebra
    have := P.away
    exact IsLocalization.Away.surj F b
  refine ⟨optionEquivLeft S.A τ N, optionEquivLeft S.A τ (F ^ m), k, ?_, fun s r u hu => ?_⟩
  · rw [PlaneFraction.coeff_zero_optionEquivLeft, map_pow]
    exact hF.pow m
  have ht : u (P.star.loc.ψ (P.p (X none))) = r := by
    change P.coords u (X none) = r
    simp [hu, splice]
  have hbu : u a * r ^ k = u (P.star.loc.ψ b) := by
    rw [← ht, ← map_pow, ← map_mul, hb]
  have hNu : u (P.star.loc.ψ b) * P.coords u (F ^ m) = P.coords u N := by
    change _ * u (P.star.loc.ψ (P.p (F ^ m))) = u (P.star.loc.ψ (P.p N))
    rw [← hN, map_pow, map_mul, map_mul]
  rw [PlaneFraction.eval_map_optionEquivLeft, PlaneFraction.eval_map_optionEquivLeft, ← hu,
    ← hNu, ← hbu]
  ring

end SectionConjecture.LogBound.PlaneAnchor
