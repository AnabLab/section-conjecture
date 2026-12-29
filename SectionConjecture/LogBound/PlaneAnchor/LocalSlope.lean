import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Inductions

/-!
# The tangent test from a local branch

A single branch in a domain suffices. No simultaneous splitting of the
finite chart or completion of the local ring is needed.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node

open Polynomial

variable {A : Type} [CommRing A]

private theorem eval_head (p : A[X]) (v : A) :
    p.eval v = v * p.divX.eval v + p.coeff 0 := by
  have h := congrArg (eval v) (X_mul_divX_add p)
  rwa [eval_add, eval_mul, eval_C, eval_X, eq_comm] at h

/-- Replacing the ordinate of a branch by its tangent preserves
the equation modulo the cube of the abscissa. -/
theorem cube_of_tangent (p : A[X]) (t z y : A) (hz : t ∣ z)
    (h₁ : t ∣ p.coeff 1) (hy : t ^ 2 ∣ y - z) (hp : p.eval y = 0) :
    t ^ 3 ∣ p.eval z := by
  have hzy : t ^ 2 ∣ z - y := by simpa only [neg_sub] using dvd_neg.mpr hy
  have hyv : t ∣ y := by
    have h₂ : t ∣ y - z := dvd_trans (dvd_pow_self t (by decide : 2 ≠ 0)) hy
    simpa only [sub_add_cancel] using dvd_add h₂ hz
  have hh : t ∣ p.divX.eval z := by
    rw [eval_head, coeff_divX]
    exact dvd_add (dvd_mul_of_dvd_left hz _) h₁
  have hd : t ^ 2 ∣ p.divX.eval z - p.divX.eval y :=
    hzy.trans (sub_dvd_eval_sub _ _ _)
  have ht : p.eval z = p.eval y + (z - y) * p.divX.eval z +
      (p.divX.eval z - p.divX.eval y) * y := by
    rw [eval_head p z, eval_head p y]
    ring
  rw [ht, hp, zero_add, pow_succ]
  exact dvd_add (mul_dvd_mul hzy hh) (mul_dvd_mul hd hyv)

variable {K : Type} [Field K] [IsDomain A]

/-- A nonzero nonunit tests the order of a scalar polynomial exactly. -/
theorem order_of_local (φ : K[X] →+* A) (ht : φ X ≠ 0) (hu : ¬ IsUnit (φ X))
    (k : ℕ) (q : K[X]) (h : (φ X) ^ k ∣ φ q) : X ^ k ∣ q := by
  induction k generalizing q with
  | zero => simp
  | succ k ih =>
    have hd : φ X ∣ φ q := dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero k)) h
    have hc : q.coeff 0 = 0 := by
      by_contra hn
      have hz : φ X ∣ φ (C (q.coeff 0)) := by
        have he := congrArg φ (X_mul_divX_add q)
        rw [map_add, map_mul] at he
        rw [← he] at hd
        exact (dvd_add_right (dvd_mul_right _ _)).mp hd
      exact hu (isUnit_of_dvd_unit hz (((isUnit_iff_ne_zero.mpr hn).map C).map φ))
    obtain ⟨r, rfl⟩ := X_dvd_iff.mpr hc
    rw [map_mul, pow_succ'] at h
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih _ ((mul_dvd_mul_iff_left ht).mp h))

/-- The ordinate y solves the plane equation on one branch of the
normalization, with tangent slope m in translated coordinates. -/
theorem tangent_test (φ : K[X] →+* A) (ht : φ X ≠ 0) (hu : ¬ IsUnit (φ X))
    (P : K[X][X]) (h₁ : X ∣ P.coeff 1)
    (m : K) (y : A) (hy : φ X ^ 2 ∣ y - φ (C m * X)) (hp : P.eval₂ φ y = 0) :
    X ^ 3 ∣ P.eval (C m * X) := by
  apply order_of_local φ ht hu
  rw [← eval_map_apply]
  apply cube_of_tangent _ _ _ y _ _ hy
  · rwa [eval_map]
  · exact map_dvd φ (dvd_mul_left X (C m))
  · rw [coeff_map]
    exact map_dvd φ h₁

end SectionConjecture.LogBound.PlaneAnchor.Node
