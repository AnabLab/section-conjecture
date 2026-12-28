import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Lifting a simple root by contraction

For the local normal form in §3 of *The p-adic section conjecture*, rescale a
polynomial with a simple residue root at zero. The resulting fixed-point map
contracts a closed ball once its coefficients are small. A second polynomial
keeps the root in a prescribed open neighbourhood.
-/

set_option autoImplicit false

namespace SectionConjecture.Phase2

open Polynomial Metric
open scoped NNReal

private theorem norm_mul_pow_le_on_unit_ball {A : Type} [NormedCommRing A]
    (a : A) {x : A} (hx : ‖x‖ ≤ 1) (n : ℕ) : ‖a * x ^ n‖ ≤ ‖a‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← mul_assoc]
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hx).trans ih)

private theorem norm_mul_pow_sub_le_on_unit_ball {A : Type} [NormedCommRing A]
    (a : A) {x y : A} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (n : ℕ) :
    ‖a * x ^ n - a * y ^ n‖ ≤ (n : ℝ) * ‖a‖ * ‖x - y‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show a * x ^ (n + 1) - a * y ^ (n + 1) =
        (a * x ^ n - a * y ^ n) * x + (a * y ^ n) * (x - y) by
      rw [pow_succ, pow_succ]
      ring]
    calc
      _ ≤ ‖(a * x ^ n - a * y ^ n) * x‖ + ‖(a * y ^ n) * (x - y)‖ := norm_add_le _ _
      _ ≤ ‖a * x ^ n - a * y ^ n‖ + ‖a‖ * ‖x - y‖ :=
        add_le_add ((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hx))
          ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
            (norm_mul_pow_le_on_unit_ball a hy n) (norm_nonneg _)))
      _ ≤ (n : ℝ) * ‖a‖ * ‖x - y‖ + ‖a‖ * ‖x - y‖ := add_le_add ih le_rfl
      _ = ((n + 1 : ℕ) : ℝ) * ‖a‖ * ‖x - y‖ := by rw [Nat.cast_succ]; ring

private theorem norm_eval₂_le_on_unit_ball {R A : Type} [CommRing R] [NormedCommRing A]
    (P : R[X]) (f : R →+* A) {δ : ℝ} (hP : ∀ n ∈ P.support, ‖f (P.coeff n)‖ ≤ δ)
    {x : A} (hx : ‖x‖ ≤ 1) : ‖P.eval₂ f x‖ ≤ (P.support.card : ℝ) * δ := by
  rw [eval₂_eq_sum, Polynomial.sum]
  calc
    _ ≤ ∑ n ∈ P.support, ‖f (P.coeff n) * x ^ n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ P.support, δ := Finset.sum_le_sum fun n hn =>
      (norm_mul_pow_le_on_unit_ball (f (P.coeff n)) hx n).trans (hP n hn)
    _ = _ := by simp

/-- Small coefficients give a fixed point of `P` at which `1 - Q` is invertible.
This is the contraction step for the branch coordinates in §3, `lem:local-normal-form`,
of *The p-adic section conjecture*. -/
theorem exists_fixed_root {R : Type} [CommRing R] (P Q : R[X]) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {A : Type} [NormedCommRing A] [CompleteSpace A] (f : R →+* A),
      (∀ n ∈ P.support, ‖f (P.coeff n)‖ ≤ δ) → (∀ n ∈ Q.support, ‖f (Q.coeff n)‖ ≤ δ) →
        ∃ z, P.eval₂ f z = z ∧ IsUnit (1 - Q.eval₂ f z) := by
  let M : ℝ := 1 + (∑ n ∈ P.support, (n : ℝ)) + P.support.card + Q.support.card
  have hsum : 0 ≤ ∑ n ∈ P.support, (n : ℝ) := Finset.sum_nonneg fun n _ => Nat.cast_nonneg n
  have hPcard : 0 ≤ (P.support.card : ℝ) := Nat.cast_nonneg _
  have hQcard : 0 ≤ (Q.support.card : ℝ) := Nat.cast_nonneg _
  have hM : 0 < M := by dsimp [M]; linarith
  let δ : ℝ := 1 / (2 * M)
  have half {c : ℝ} (hc : c ≤ M) : c * δ ≤ 1 / 2 := by
    change c * (1 / (2 * M)) ≤ 1 / 2
    rw [mul_one_div]
    apply (div_le_iff₀ (by positivity : 0 < 2 * M)).2
    calc
      c ≤ M := hc
      _ = (1 / 2 : ℝ) * (2 * M) := by ring
  refine ⟨δ, div_pos zero_lt_one (mul_pos zero_lt_two hM), ?_⟩
  intro A _ _ f hP hQ
  let S := closedBall (0 : A) 1
  have hnear {x : A} (hx : x ∈ S) : ‖x‖ ≤ 1 := by
    simpa only [dist_zero_right] using mem_closedBall.mp hx
  have hMaps : Set.MapsTo (P.eval₂ f) S S := by
    intro x hx
    apply mem_closedBall.mpr
    rw [dist_zero_right]
    exact (norm_eval₂_le_on_unit_ball P f hP (hnear hx)).trans
      ((half (by dsimp [M]; linarith : (P.support.card : ℝ) ≤ M)).trans (by norm_num))
  have hLip {x y : A} (hx : x ∈ S) (hy : y ∈ S) :
      dist (P.eval₂ f x) (P.eval₂ f y) ≤ (1 / 2 : ℝ) * dist x y := by
    simp only [dist_eq_norm, eval₂_eq_sum, Polynomial.sum, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ n ∈ P.support, ‖f (P.coeff n) * x ^ n - f (P.coeff n) * y ^ n‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ P.support, (n : ℝ) * δ * ‖x - y‖ := Finset.sum_le_sum fun n hn =>
        (norm_mul_pow_sub_le_on_unit_ball (f (P.coeff n)) (hnear hx) (hnear hy) n).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hP n hn) (Nat.cast_nonneg n))
            (norm_nonneg _))
      _ = ((∑ n ∈ P.support, (n : ℝ)) * δ) * ‖x - y‖ := by simp only [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (half (by dsimp [M]; linarith)) (norm_nonneg _)
  have hContr : ContractingWith (1 / 2 : ℝ≥0) (hMaps.restrict (P.eval₂ f) S S) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    change dist (P.eval₂ f (x : A)) (P.eval₂ f (y : A)) ≤
      ((1 / 2 : ℝ≥0) : ℝ) * dist (x : A) (y : A)
    simpa using hLip x.property y.property
  obtain ⟨z, hz, hfix, _, _⟩ := ContractingWith.exists_fixedPoint'
    isClosed_closedBall.isComplete hMaps hContr (mem_closedBall_self zero_le_one) (edist_ne_top _ _)
  refine ⟨z, hfix.eq, isUnit_one_sub_of_norm_lt_one ?_⟩
  exact (norm_eval₂_le_on_unit_ball Q f hQ (hnear hz)).trans_lt
    ((half (by dsimp [M]; linarith : (Q.support.card : ℝ) ≤ M)).trans_lt (by norm_num))

/-- Rescale the simple-root equation and the unit condition to polynomials that both
reduce to zero. This supplies the fixed-point equations for the local branch construction
in §3, `lem:local-normal-form`, of *The p-adic section conjecture*. -/
theorem exists_simple_root_contraction {R K : Type} [CommRing R] [CommRing K] (g : R →+* K)
    (G D : R[X]) (h₀ : g (G.coeff 0) = 0) (h₁ : g (G.coeff 1) = 1) (hD : g (D.coeff 0) = 1) :
    ∃ U Q : R[X], U.map g = 0 ∧ Q.map g = 0 ∧
      ∀ {A : Type} [CommRing A] (f : R →+* A) (z : A),
        U.eval₂ f z = z → IsUnit (1 - Q.eval₂ f z) →
          ∃ w : A, G.eval₂ f w = 0 ∧ IsUnit (D.eval₂ f w) := by
  let T : R[X] := -C (G.coeff 0) * (1 + X)
  have hT : T.map g = 0 := by simp [T, h₀]
  have hGcomp : (G.divX.comp T).map g = 1 := by
    rw [map_comp, hT, comp_zero, ← coeff_zero_eq_eval_zero, coeff_map, coeff_divX, zero_add, h₁, C_1]
  have hDcomp : (D.comp T).map g = 1 := by
    rw [map_comp, hT, comp_zero, ← coeff_zero_eq_eval_zero, coeff_map, hD, C_1]
  refine ⟨(1 + X) * (1 - G.divX.comp T), 1 - D.comp T, ?_, ?_, ?_⟩
  · simp [Polynomial.map_sub, hGcomp]
  · simp [Polynomial.map_sub, hDcomp]
  · intro A _ f z hz hu
    let w := T.eval₂ f z
    have hfix : (1 + z) * (1 - G.divX.eval₂ f w) = z := by
      simpa only [eval₂_mul, eval₂_add, eval₂_sub, eval₂_one, eval₂_X, eval₂_comp] using hz
    have hmul : (1 + z) * G.divX.eval₂ f w = 1 := by
      rw [mul_sub, mul_one] at hfix
      apply add_left_cancel (a := z)
      simpa only [add_comm (1 : A) z] using (sub_eq_iff_eq_add.mp hfix).symm
    have hw : w = -f (G.coeff 0) * (1 + z) := by simp [w, T, eval₂_mul]
    refine ⟨w, ?_, ?_⟩
    · have hsplit := congrArg (fun p : R[X] => p.eval₂ f w) (X_mul_divX_add G)
      simp only [eval₂_add, eval₂_mul, eval₂_X, eval₂_C] at hsplit
      have hprod := congrArg (fun x : A => x * G.divX.eval₂ f w) hw
      rw [mul_assoc, hmul, mul_one] at hprod
      rw [← hsplit, hprod, neg_add_cancel]
    · simpa only [eval₂_sub, eval₂_one, eval₂_comp, sub_sub_cancel] using hu

end SectionConjecture.Phase2
