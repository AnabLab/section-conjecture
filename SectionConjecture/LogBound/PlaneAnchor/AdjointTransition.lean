import SectionConjecture.LogBound.PlaneAnchor.AdjointNumerator
import SectionConjecture.LogBound.PlaneAnchor.AdjointOverlap
import OAI.AlgebraicGeometry.Foundations.Scheme.HomogeneousEvalMap
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Tactic.LinearCombination

/-!
# Transition of adjoint forms on the two projective charts

Work in any common ring of sections, with coordinates ordered Y,Z,X.
Euler's identity supplies the missing partial on each chart. We only use
inversion of the transition coordinate, never of a partial derivative.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Adjoint

open MvPolynomial OAI.AlgebraicGeometry.Foundations.Scheme.HomogeneousEvalMap

variable {A R : Type} [CommRing A] [CommRing R]
  {F : MvPolynomial (Fin 3) A} {d a b : ℕ}
  {φ : A →+* R} {x y r t : R}

theorem plane_euler (hF : F.IsHomogeneous d) {v : Fin 3 → R}
    (eq : eval₂Hom φ v F = 0) :
    v 0 * eval₂Hom φ v (pderiv 0 F) + v 1 * eval₂Hom φ v (pderiv 1 F) +
      v 2 * eval₂Hom φ v (pderiv 2 F) = 0 := by
  simpa only [Fin.sum_univ_three, map_add, map_mul, eval₂Hom_X', map_nsmul, eq, smul_zero]
    using congrArg (eval₂Hom φ v) hF.sum_X_mul_pderiv

private theorem x_chart (xt : x * t = 1) (ty : t * y = r)
    {H : MvPolynomial (Fin 3) A} {n : ℕ} (hH : H.IsHomogeneous n) :
    eval₂Hom φ ![r, t, 1] H = t ^ n * eval₂Hom φ ![y, 1, x] H := by
  have h : (fun i => t * ![y, 1, x] i) = ![r, t, 1] := by
    funext i
    fin_cases i <;> simp [ty, mul_comm t x, xt]
  exact h ▸ eval₂_mul_of_isHomogeneous hH φ t ![y, 1, x]

private theorem z_chart (xt : x * t = 1) (ty : t * y = r)
    {H : MvPolynomial (Fin 3) A} {n : ℕ} (hH : H.IsHomogeneous n) :
    eval₂Hom φ ![y, 1, x] H = x ^ n * eval₂Hom φ ![r, t, 1] H := by
  rw [x_chart xt ty hH, ← mul_assoc, ← mul_pow, xt, one_pow, one_mul]

/-- The split on Z = 1, with the last term in the other chart. -/
theorem Numerators.overlap (N : Numerators F d a b)
    (hd : 3 ≤ d) (hF : F.IsHomogeneous d)
    (xt : x * t = 1) (ty : t * y = r) (eq : eval₂Hom φ ![y, 1, x] F = 0) :
    y ^ (a + b - 1) * ((a : R) * y * eval₂Hom φ ![y, 1, x] (pderiv 0 F) -
      ((a + b : ℕ) : R) * x * (-eval₂Hom φ ![y, 1, x] (pderiv 2 F))) =
    x ^ (a + 1) * eval₂Hom φ ![y, 1, x] N.L +
      x ^ (d - 3 + a + 1) * eval₂Hom φ ![r, t, 1] N.R := by
  have e := plane_euler hF eq
  change y * _ + 1 * _ + x * _ = 0 at e
  have s := congrArg (eval₂Hom φ ![y, 1, x]) N.split
  simp only [map_mul, map_sub, map_add, map_pow, map_natCast, eval₂Hom_X',
    Matrix.cons_val_zero, Matrix.cons_val_one, show ![y, 1, x] (2 : Fin 3) = x by rfl, eq, zero_mul, sub_zero,
    one_pow, one_mul] at s
  rw [z_chart xt ty N.hR, show d + a - 2 = d - 3 + a + 1 by omega] at s
  rw [← s, Nat.cast_add]
  congr 1
  linear_combination (a : R) * e

variable {M : Type} [AddCommGroup M] [Module R M] (D : R →+ M)
  (mul : ∀ z w, D (z * w) = z • D w + w • D z)
  (hd : 3 ≤ d) (hF : F.IsHomogeneous d) (xt : x * t = 1) (ty : t * y = r)
  (eq : eval₂Hom φ ![y, 1, x] F = 0)
  {ω η : M}
  (dx : D x = eval₂Hom φ ![y, 1, x] (pderiv 0 F) • ω)
  (dy : D y = (-eval₂Hom φ ![y, 1, x] (pderiv 2 F)) • ω)
  (dt : D t = eval₂Hom φ ![r, t, 1] (pderiv 0 F) • η)
  (dr : D r = (-eval₂Hom φ ![r, t, 1] (pderiv 1 F)) • η)
  (cop : IsCoprime (eval₂Hom φ ![y, 1, x] (pderiv 0 F))
    (-eval₂Hom φ ![y, 1, x] (pderiv 2 F)))

include mul hd hF xt ty eq dx dy dt dr cop

/-- The low columns agree on the entire overlap. -/
theorem low_transition :
    ω = -(t ^ (d - 3) • η) ∧ ∀ k l : ℕ, k + l ≤ d - 3 →
      (x ^ k * y ^ l) • ω = (-(t ^ (d - 3 - (k + l)) * r ^ l)) • η := by
  apply adjoint_transition D mul xt dx dy ty dt dr cop
  · rw [show d - 3 + 2 = d - 1 by omega]
    exact x_chart xt ty hF.pderiv
  · have ex : eval₂Hom φ ![r, t, 1] F = 0 := by rw [x_chart xt ty hF, eq, mul_zero]
    have e := plane_euler hF ex
    change r * _ + t * _ + 1 * _ = 0 at e
    rw [show d - 3 + 2 = d - 1 by omega, mul_neg, mul_neg, ← x_chart xt ty hF.pderiv]
    linear_combination e

/-- The difference of the high columns is exact on the same overlap. -/
theorem high_transition (N : Numerators F d a b) (ha : 0 < a) :
    (-eval₂Hom φ ![y, 1, x] N.L) • ω - (-eval₂Hom φ ![r, t, 1] N.R) • η =
      D (t ^ a * y ^ (a + b)) :=
  adjoint_primitive D mul xt dx dy ha (by omega : 0 < a + b)
    (low_transition D mul hd hF xt ty eq dx dy dt dr cop).1 (N.overlap hd hF xt ty eq)

end SectionConjecture.LogBound.PlaneAnchor.Adjoint
