import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Basic.Complex.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Localization.Integral
import Mathlib.Tactic.LinearCombination

/-! Specializing the separability and pole tests of the generating line. -/

set_option autoImplicit false
noncomputable section
open Polynomial
open scoped nonZeroDivisors

namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine

private theorem clear_bezout {R K : Type} [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (P Q : R[X])
    (h : IsCoprime (P.map (algebraMap R K)) (Q.map (algebraMap R K))) :
    ∃ t : R, t ≠ 0 ∧ ∃ U V : R[X], U * P + V * Q = C t := by
  obtain ⟨u, v, huv⟩ := h
  obtain ⟨b, hb, hu⟩ := IsLocalization.integerNormalization_spec R⁰ u
  obtain ⟨d, hd, hv⟩ := IsLocalization.integerNormalization_spec R⁰ v
  rw [Algebra.smul_def, Polynomial.algebraMap_apply] at hu hv
  refine ⟨b * d, mul_ne_zero (nonZeroDivisors.ne_zero hb) (nonZeroDivisors.ne_zero hd),
    C d * IsLocalization.integerNormalization R⁰ u,
    C b * IsLocalization.integerNormalization R⁰ v, ?_⟩
  apply Polynomial.map_injective (algebraMap R K) (IsFractionRing.injective R K)
  simp only [Polynomial.map_add, Polynomial.map_mul, hu, hv, map_C, _root_.map_mul]
  linear_combination C (algebraMap R K b) * C (algebraMap R K d) * huv

private theorem specialize_bezout {R L : Type} [CommRing R] [Field L]
    {P Q U V : R[X]} {t : R} (h : U * P + V * Q = C t) (φ : R →+* L)
    (ht : φ t ≠ 0) : IsCoprime (P.map φ) (Q.map φ) := by
  refine ⟨C (φ t)⁻¹ * U.map φ, C (φ t)⁻¹ * V.map φ, ?_⟩
  rw [mul_assoc, mul_assoc, ← mul_add, ← Polynomial.map_mul, ← Polynomial.map_mul,
    ← Polynomial.map_add, h, map_C, ← _root_.map_mul, inv_mul_cancel₀ ht, _root_.map_one]

/-- Clear the Bézout certificates against the derivative and the denominator.
One nonvanishing condition preserves both after specializing the parameters. -/
theorem specialization {ι : Type} (Q D : (MvPolynomial ι ℂ)[X])
    (h : (Q.map (algebraMap (MvPolynomial ι ℂ) (FractionRing (MvPolynomial ι ℂ)))).Separable)
    (hd : IsCoprime (Q.map (algebraMap (MvPolynomial ι ℂ) (FractionRing (MvPolynomial ι ℂ))))
      (D.map (algebraMap (MvPolynomial ι ℂ) (FractionRing (MvPolynomial ι ℂ))))) :
    ∃ T : MvPolynomial ι ℂ, T ≠ 0 ∧ ∀ a : ι → ℂ, MvPolynomial.eval a T ≠ 0 →
      (Q.map (MvPolynomial.eval a)).Separable ∧
      IsCoprime (Q.map (MvPolynomial.eval a)) (D.map (MvPolynomial.eval a)) := by
  rw [separable_def, derivative_map] at h
  obtain ⟨S, hs, U, V, e⟩ := clear_bezout Q (derivative Q) h
  obtain ⟨T, ht, W, Z, d⟩ := clear_bezout Q D hd
  refine ⟨S * T, mul_ne_zero hs ht, fun a ha => ?_⟩
  rw [_root_.map_mul, mul_ne_zero_iff] at ha
  rw [separable_def, derivative_map]
  exact ⟨specialize_bezout e _ ha.1, specialize_bezout d _ ha.2⟩

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine
