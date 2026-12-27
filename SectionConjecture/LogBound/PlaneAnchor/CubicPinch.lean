import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Ring

/-!
# The affine pinching square of the split cubic

This file proves the kernel, finiteness, equalizer and conductor assertions for the
parametrization of the split nodal cubic, as in C2.16b of the plan on issue #2721
and the target of issue #3214.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.SplitCubic

variable {K : Type*} [CommRing K]

/-- The map on the affine chart of the nodal Legendre cubic. -/
def param (K : Type*) [CommRing K] : MvPolynomial (Fin 2) K →ₐ[K] Polynomial K :=
  MvPolynomial.aeval ![Polynomial.X ^ 2 + 1, Polynomial.X * (Polynomial.X ^ 2 + 1)]

namespace CubicPinch

open Polynomial

/-- The first coordinate inclusion. -/
def lift : Polynomial K →ₐ[K] MvPolynomial (Fin 2) K :=
  Polynomial.aeval (MvPolynomial.X (0 : Fin 2))

/-- Substitution by the first coordinate of the parametrization. -/
def subst : Polynomial K →ₐ[K] Polynomial K :=
  Polynomial.aeval (X ^ 2 + 1)

/-- The equation of the affine nodal cubic. -/
def relation : MvPolynomial (Fin 2) K :=
  MvPolynomial.X (1 : Fin 2) ^ 2 -
    MvPolynomial.X (0 : Fin 2) ^ 2 * (MvPolynomial.X (0 : Fin 2) - 1)

/-- The parametrization sends the first coordinate inclusion to substitution. -/
@[simp] lemma param_lift (a : Polynomial K) : param K (lift a) = subst a := by
  unfold lift subst
  rw [← Polynomial.aeval_algHom_apply]
  simp [param]

/-- The cubic equation vanishes under the parametrization. -/
@[simp] lemma param_relation : param K (relation (K := K)) = 0 := by
  simp [param, relation]
  ring

/-- Reduction modulo the monic quadratic equation in the second coordinate. -/
lemma normal_form (f : MvPolynomial (Fin 2) K) :
    ∃ a b : Polynomial K, ∃ q, f = lift a + MvPolynomial.X 1 * lift b + relation * q := by
  induction f using MvPolynomial.induction_on with
  | C c =>
      refine ⟨C c, 0, 0, ?_⟩
      simp [lift]
  | add f g hf hg =>
      obtain ⟨a, b, q, rfl⟩ := hf
      obtain ⟨c, d, r, rfl⟩ := hg
      refine ⟨a + c, b + d, q + r, ?_⟩
      simp only [map_add]
      ring
  | mul_X f j hf =>
      obtain ⟨a, b, q, rfl⟩ := hf
      fin_cases j
      · refine ⟨a * X, b * X, q * MvPolynomial.X 0, ?_⟩
        simp only [map_mul, lift, Polynomial.aeval_X, Fin.mk_zero]
        ring
      · refine ⟨X ^ 2 * (X - 1) * b, a, q * MvPolynomial.X 1 + lift b, ?_⟩
        simp only [map_mul, map_pow, map_sub, map_one, lift, Polynomial.aeval_X]
        dsimp [relation]
        ring

/-- Every polynomial has an even and an odd part relative to `z² + 1`. -/
lemma finite_form (p : Polynomial K) :
    ∃ a b : Polynomial K, p = subst a + X * subst b := by
  induction p using Polynomial.induction_on with
  | C c =>
      refine ⟨C c, 0, ?_⟩
      simp [subst]
  | add p q hp hq =>
      obtain ⟨a, b, rfl⟩ := hp
      obtain ⟨c, d, rfl⟩ := hq
      refine ⟨a + c, b + d, ?_⟩
      simp only [map_add]
      ring
  | monomial n c hp =>
      obtain ⟨a, b, h⟩ := hp
      refine ⟨(X - 1) * b, a, ?_⟩
      rw [pow_succ, ← mul_assoc, h]
      simp only [map_mul, map_sub, map_one, subst, Polynomial.aeval_X]
      ring

/-- Substitution by `z² + 1` is injective over an arbitrary coefficient ring. -/
lemma subst_eq_zero {a : Polynomial K} (h : subst a = 0) : a = 0 := by
  have he : expand K 2 (a.comp (X + C 1)) = 0 := by
    simpa [expand_eq_comp_X_pow, comp_assoc, subst, ← comp_eq_aeval] using h
  have hz : a.comp (X + C 1) = 0 :=
    (expand_injective (by decide : 0 < 2)) (he.trans (map_zero _).symm)
  exact comp_X_add_C_eq_zero_iff.mp hz

/-- The substituted polynomial is unchanged when the parameter is negated. -/
lemma subst_comp_neg (a : Polynomial K) : (subst a).comp (-X) = subst a := by
  simp [subst, ← comp_eq_aeval, comp_assoc]

/-- Even and odd substituted parts cannot cancel when two is invertible. -/
lemma parts_eq_zero (h2 : IsUnit (2 : K)) {a b : Polynomial K}
    (h : subst a + X * subst b = 0) : a = 0 ∧ b = 0 := by
  have hn : subst a - X * subst b = 0 := by
    have := congrArg (fun p : Polynomial K ↦ p.comp (-X)) h
    simpa [add_comp, mul_comp, subst_comp_neg, sub_eq_add_neg] using this
  have hs : (2 : Polynomial K) * subst a = 0 := by
    calc
      2 * subst a = (subst a + X * subst b) + (subst a - X * subst b) := by ring
      _ = 0 := by rw [h, hn, add_zero]
  have ha : subst a = 0 := (h2.map (C : K →+* Polynomial K)).mul_left_cancel
    (by simpa only [C_ofNat, mul_zero] using hs)
  have hb : subst b = 0 := mul_X_pow_eq_zero (n := 1) (by simpa [ha, mul_comm] using h)
  exact ⟨subst_eq_zero ha, subst_eq_zero hb⟩

/-- Evaluation of a substituted polynomial at either branch is its constant term. -/
lemma eval_subst (a : Polynomial K) (t : K) (ht : t ^ 2 = -1) :
    (subst a).eval t = a.eval 0 := by
  simp [subst, ← comp_eq_aeval, eval_comp, ht]

/-- A square root of minus one is a unit. -/
lemma branch_unit (i : K) (hi : i ^ 2 = -1) : IsUnit i := by
  apply isUnit_iff_dvd_one.mpr
  refine ⟨-i, ?_⟩
  calc
    1 = -(i ^ 2) := by simp [hi]
    _ = i * -i := by ring

/-- Equal values of an affine linear function at the branches kill its slope. -/
lemma slope_zero (i : K) (hi : i ^ 2 = -1) (h2 : IsUnit (2 : K)) {a b : K}
    (h : a + i * b = a + (-i) * b) : b = 0 := by
  have hz : (2 * i) * b = 0 := by
    calc
      (2 * i) * b = (a + i * b) - (a + (-i) * b) := by ring
      _ = 0 := sub_eq_zero.mpr h
  exact (h2.mul (branch_unit i hi)).mul_left_cancel (by simpa using hz)

/-- The kernel of the parametrization is generated by the cubic equation. -/
lemma kernel (h2 : IsUnit (2 : K)) (f : MvPolynomial (Fin 2) K) :
    param K f = 0 ↔ relation ∣ f := by
  constructor
  · intro hf
    obtain ⟨a, b, q, h⟩ := normal_form f
    have he : subst a + X * subst (X * b) = 0 := by
      rw [h] at hf
      simp only [map_add, map_mul, param_lift, param_relation, zero_mul, add_zero] at hf
      simpa [param, subst, mul_assoc] using hf
    obtain ⟨ha, hb⟩ := parts_eq_zero h2 he
    have hb' : b = 0 := mul_X_pow_eq_zero (n := 1) (by simpa [mul_comm] using hb)
    refine ⟨q, ?_⟩
    simpa [ha, hb'] using h
  · rintro ⟨q, rfl⟩
    simp

/-- The parametrization has the same value at the two branches. -/
lemma eval_param (i : K) (hi : i ^ 2 = -1) (f : MvPolynomial (Fin 2) K) :
    (param K f).eval i = (param K f).eval (-i) := by
  obtain ⟨a, b, q, rfl⟩ := normal_form f
  have hn : (-i) ^ 2 = -1 := by simpa using hi
  simp only [map_add, map_mul, param_lift, param_relation, zero_mul, add_zero]
  simp [param, eval_subst a i hi, eval_subst a (-i) hn, hi]

/-- The image is the equalizer of the two branch evaluations. -/
lemma image (i : K) (hi : i ^ 2 = -1) (h2 : IsUnit (2 : K)) (p : Polynomial K) :
    (∃ f, param K f = p) ↔ p.eval i = p.eval (-i) := by
  constructor
  · rintro ⟨f, rfl⟩
    exact eval_param i hi f
  · intro hp
    obtain ⟨a, b, h⟩ := finite_form p
    have hn : (-i) ^ 2 = -1 := by simpa using hi
    have he : a.eval 0 + i * b.eval 0 = a.eval 0 + (-i) * b.eval 0 := by
      simpa only [h, eval_add, eval_mul, eval_X, eval_subst a i hi,
        eval_subst b i hi, eval_subst a (-i) hn, eval_subst b (-i) hn] using hp
    have hb : X ∣ b := X_dvd_iff.mpr (by
      simpa only [coeff_zero_eq_eval_zero] using slope_zero i hi h2 he)
    obtain ⟨c, rfl⟩ := hb
    refine ⟨lift a + MvPolynomial.X 1 * lift c, ?_⟩
    rw [h]
    simp only [map_add, map_mul, param_lift]
    simp [param, subst, mul_assoc]

/-- The ideal of the two labelled branches is generated by `z² + 1`. -/
lemma conductor (i : K) (hi : i ^ 2 = -1) (h2 : IsUnit (2 : K)) (p : Polynomial K) :
    p.eval i = 0 ∧ p.eval (-i) = 0 ↔ (X ^ 2 + 1) ∣ p := by
  have hn : (-i) ^ 2 = -1 := by simpa using hi
  constructor
  · rintro ⟨hp, hm⟩
    obtain ⟨a, b, h⟩ := finite_form p
    have he : a.eval 0 + i * b.eval 0 = 0 := by
      simpa only [h, eval_add, eval_mul, eval_X, eval_subst a i hi,
        eval_subst b i hi] using hp
    have hem : a.eval 0 + (-i) * b.eval 0 = 0 := by
      simpa only [h, eval_add, eval_mul, eval_X, eval_subst a (-i) hn,
        eval_subst b (-i) hn] using hm
    have hb0 : b.eval 0 = 0 := slope_zero i hi h2 (he.trans hem.symm)
    have ha0 : a.eval 0 = 0 := by simpa [hb0] using he
    obtain ⟨c, hc⟩ := X_dvd_iff.mpr (by simpa only [coeff_zero_eq_eval_zero] using ha0)
    obtain ⟨d, hd⟩ := X_dvd_iff.mpr (by simpa only [coeff_zero_eq_eval_zero] using hb0)
    refine ⟨subst c + X * subst d, ?_⟩
    rw [h, hc, hd]
    simp only [map_mul, subst, aeval_X]
    ring
  · rintro ⟨q, rfl⟩
    simp [hi]

end CubicPinch

/-- The relation, finiteness and conductor square of the pinching, after
any base change in which the two branches are disjoint and labelled. -/
theorem pinch (i : K) (hi : i ^ 2 = -1) (h2 : IsUnit (2 : K)) :
    (∀ f, param K f = 0 ↔
      (MvPolynomial.X (1 : Fin 2) ^ 2 -
        MvPolynomial.X (0 : Fin 2) ^ 2 * (MvPolynomial.X (0 : Fin 2) - 1)) ∣ f) ∧
    (∀ p, ∃ f g, p = param K f + Polynomial.X * param K g) ∧
    (∀ p : Polynomial K, (∃ f, param K f = p) ↔ p.eval i = p.eval (-i)) ∧
    (∀ p : Polynomial K, p.eval i = 0 ∧ p.eval (-i) = 0 ↔
      (Polynomial.X ^ 2 + 1) ∣ p) := by
  refine ⟨CubicPinch.kernel h2, ?_, CubicPinch.image i hi h2, CubicPinch.conductor i hi h2⟩
  intro p
  obtain ⟨a, b, h⟩ := CubicPinch.finite_form p
  exact ⟨CubicPinch.lift a, CubicPinch.lift b, by simpa using h⟩

end SectionConjecture.LogBound.PlaneAnchor.SplitCubic
