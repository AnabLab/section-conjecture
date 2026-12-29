import SectionConjecture.LogBound.PlaneAnchor.DirectionTest
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.ModerateGrowth

/-!
# The cost of normalizing the vertical equation

Only the reciprocal of the direction test is needed in addition to
bounds for the original affine coordinates. The powers of the leading
coefficient in the two discriminants enter with opposite signs when
one passes from a coefficient estimate to an inverse estimate.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Comb

open Polynomial
open scoped Polynomial.Bivariate
open OAI.AlgebraicGeometry.ZilberPink.Coefficients

variable {T R : Type} [CommRing R] {g : Growth T}

private lemma pow_bound {f : T → ℂ} (h : g.Bound f) (k : ℕ) :
    g.Bound (fun t => f t ^ k) := by
  induction k with
  | zero => simpa using (Growth.const (g := g) (1 : ℂ))
  | succ k ih => simpa only [pow_succ] using ih.mul h

private lemma inverse_factor (x : T → R →+* ℂ)
    (cost : ∀ a, g.Bound (fun t => x t a)) {a b : R}
    (ne : ∀ t, x t (a * b) ≠ 0)
    (pay : g.Bound (fun t => (x t (a * b))⁻¹)) :
    g.Bound (fun t => (x t a)⁻¹) ∧ g.Bound (fun t => (x t b)⁻¹) := by
  have nz (t) := mul_ne_zero_iff.mp ((map_mul (x t) a b).symm.trans_ne (ne t))
  constructor
  · refine ((cost b).mul pay).congr fun t => ?_
    rw [map_mul, mul_inv, mul_left_comm, mul_inv_cancel₀ (nz t).2, mul_one]
  · refine ((cost a).mul pay).congr fun t => ?_
    rw [map_mul, mul_inv, ← mul_assoc, mul_inv_cancel₀ (nz t).1, one_mul]

/-- The branch polynomial of the monic equation in the unchanged ordinate. -/
def normalizedBranch (d : ℕ) (l : R) (P : R[X][Y]) (x : R →+* ℂ) : ℂ[X] :=
  C ((x l)⁻¹ ^ (d - 1 + d)) * (ramification d P).map x

theorem normalizedBranch_eval (d : ℕ) (l : R) (P : R[X][Y]) (x : R →+* ℂ) (z : ℂ) :
    (normalizedBranch d l P x).eval z =
      ramification d (C (x l)⁻¹ * (P.map (mapRingHom x)).map (evalRingHom z)) := by
  rw [normalizedBranch, eval_mul, eval_C, ramification_scale, ramification_map,
    ramification_map, coe_mapRingHom, coe_evalRingHom]

/-- Pay for both covers at once, after making the ordinate polynomial monic. -/
theorem normalizedBranch_bounds (d m : ℕ) (l : R) (P : R[X][Y]) (x : T → R →+* ℂ)
    (cost : ∀ a, g.Bound (fun t => x t a))
    (ne : ∀ t, x t (directionValue d m l P) ≠ 0)
    (pay : g.Bound (fun t => (x t (directionValue d m l P))⁻¹)) :
    let D := fun t => normalizedBranch d l P (x t)
    g.Bound (fun t => (x t l)⁻¹) ∧
    (∀ j, g.Bound (fun t => (D t).coeff j)) ∧
    g.Bound (fun t => ((D t).coeff m)⁻¹) ∧
    g.Bound (fun t => (ramification m (D t))⁻¹) ∧
    ∀ t, x t l ≠ 0 ∧ (D t).coeff m ≠ 0 ∧ ramification m (D t) ≠ 0 := by
  dsimp only
  let A := ramification d P
  let e := d - 1 + d
  let r := m - 1 + m
  have h (t) : x t l ≠ 0 ∧ x t (A.coeff m * ramification m A) ≠ 0 :=
    mul_ne_zero_iff.mp ((map_mul (x t) l _).symm.trans_ne (ne t))
  obtain ⟨hl, hA⟩ := inverse_factor x cost (a := l) (b := A.coeff m * ramification m A) ne pay
  obtain ⟨hc, hd⟩ := inverse_factor x cost (a := A.coeff m) (b := ramification m A)
    (fun t => (h t).2) hA
  refine ⟨hl, fun j => ?_, ?_, ?_, fun t => ⟨(h t).1, ?_⟩⟩
  · refine ((pow_bound hl e).mul (cost (A.coeff j))).congr fun t => ?_
    rw [normalizedBranch, coeff_C_mul, coeff_map]
  · refine ((pow_bound (cost l) e).mul hc).congr fun t => ?_
    rw [normalizedBranch, coeff_C_mul, coeff_map, mul_inv, ← inv_pow, inv_inv]
  · refine ((pow_bound (pow_bound (cost l) e) r).mul hd).congr fun t => ?_
    rw [normalizedBranch, ramification_scale, ramification_map, mul_inv,
      ← inv_pow, ← inv_pow, inv_inv]
  · have hz := mul_ne_zero_iff.mp ((map_mul (x t) (A.coeff m) _).symm.trans_ne (h t).2)
    have ht := pow_ne_zero e (inv_ne_zero (h t).1)
    rw [normalizedBranch, coeff_C_mul, coeff_map, ramification_scale, ramification_map]
    exact ⟨mul_ne_zero ht hz.1, mul_ne_zero (pow_ne_zero r ht) hz.2⟩

end SectionConjecture.LogBound.PlaneAnchor.Comb
