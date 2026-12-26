import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Descent of a removable transverse pole

This file proves C2 step 12 of the curve construction plan on issue #2721:
a transverse pole removable at separating complex points clears over the algebraic base.
The standalone statement is specified in issue #3407.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open Polynomial Filter Topology

namespace AlgebraicFace

/-- Taking the punctured limit identifies the constant coefficient after specialization. -/
lemma constant_coeff_eq {A : Type*} [CommRing A] (σ : A →+* ℂ)
    (P H : A[X]) (k : ℕ) (F : ℂ → ℂ) (L : ℂ)
    (hl : Tendsto F (𝓝[≠] (0 : ℂ)) (𝓝 L))
    (he : ∀ᶠ w in 𝓝[≠] (0 : ℂ),
      (P.map σ).eval w = w ^ k * (H.map σ).eval w * F w) :
    σ (P.coeff 0) = (0 : ℂ) ^ k * σ (H.coeff 0) * L := by
  have hP : Tendsto (fun w : ℂ ↦ (P.map σ).eval w) (𝓝[≠] (0 : ℂ))
      (𝓝 (σ (P.coeff 0))) := by
    simpa only [← coeff_zero_eq_eval_zero, coeff_map] using
      ((P.map σ).continuousWithinAt (s := {0}ᶜ) (a := 0)).tendsto
  have hH : Tendsto (fun w : ℂ ↦ (H.map σ).eval w) (𝓝[≠] (0 : ℂ))
      (𝓝 (σ (H.coeff 0))) := by
    simpa only [← coeff_zero_eq_eval_zero, coeff_map] using
      ((H.map σ).continuousWithinAt (s := {0}ᶜ) (a := 0)).tendsto
  have hw : Tendsto (fun w : ℂ ↦ w) (𝓝[≠] (0 : ℂ)) (𝓝 (0 : ℂ)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique_of_eventuallyEq hP (((hw.pow k).mul hH).mul hl) he

end AlgebraicFace

/-- A transverse pole clears already over the base if it clears at each
member of a separating family of complex points. No uniform radius is needed. -/
theorem algebraic_face {A S : Type*} [CommRing A]
    (σ : S → A →+* ℂ) (sep : ∀ a : A, (∀ s, σ s a = 0) → a = 0)
    (P H : A[X]) (k : ℕ) (hunit : IsUnit (H.coeff 0))
    (F : S → ℂ → ℂ) (L : S → ℂ)
    (hl : ∀ s, Tendsto (F s) (𝓝[≠] (0 : ℂ)) (𝓝 (L s)))
    (he : ∀ s, ∀ᶠ w in 𝓝[≠] (0 : ℂ),
      (P.map (σ s)).eval w = w ^ k * (H.map (σ s)).eval w * F s w) :
    ∃ (Q : A[X]) (a : A), P = X ^ k * Q ∧ H.coeff 0 * a = Q.coeff 0 ∧
      ∀ s, σ s a = L s := by
  induction k generalizing P with
  | zero =>
    obtain ⟨b, hb⟩ := hunit.exists_right_inv
    let a : A := b * P.coeff 0
    have ha : H.coeff 0 * a = P.coeff 0 := by
      simp [a, ← mul_assoc, hb]
    refine ⟨P, a, by simp, ha, ?_⟩
    intro s
    apply mul_left_cancel₀ (hunit.map (σ s)).ne_zero
    rw [← map_mul, ha]
    simpa using AlgebraicFace.constant_coeff_eq (σ s) P H 0 (F s) (L s) (hl s) (he s)
  | succ k ih =>
    have hP : P.coeff 0 = 0 := by
      apply sep
      intro s
      simpa using
        AlgebraicFace.constant_coeff_eq (σ s) P H (k + 1) (F s) (L s) (hl s) (he s)
    have hdiv : P = X * P.divX := by
      simpa only [hP, C_0, add_zero] using (X_mul_divX_add P).symm
    have he' : ∀ s, ∀ᶠ w in 𝓝[≠] (0 : ℂ),
        (P.divX.map (σ s)).eval w = w ^ k * (H.map (σ s)).eval w * F s w := by
      intro s
      filter_upwards [he s, self_mem_nhdsWithin] with w hw hw0
      have hw0 : w ≠ 0 := hw0
      rw [hdiv, Polynomial.map_mul, map_X, eval_mul, eval_X] at hw
      apply mul_left_cancel₀ hw0
      simpa only [pow_succ', mul_assoc] using hw
    obtain ⟨Q, a, hQ, ha, hL⟩ := ih P.divX he'
    refine ⟨Q, a, ?_, ha, hL⟩
    rw [hdiv, hQ, pow_succ', mul_assoc]

end SectionConjecture.LogBound.PlaneAnchor
