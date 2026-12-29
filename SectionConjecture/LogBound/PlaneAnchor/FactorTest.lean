import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Leading terms on the time-zero face

This file proves the polynomial factorization and face identity of C2 step 1 of the plan on
issue #2721, as specified in issue #3020. The remaining factor is a unit on the entire
time-zero face when the initial homogeneous form is a unit in the smoothing direction.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor
open MvPolynomial

variable {A I : Type} [CommRing A]

/-- Time and the independent coefficients on the new chart. -/
def perturb (b : I → A) (i : I) : MvPolynomial (Option I) A :=
  X none * C (b i) + X none ^ 2 * X (some i)

/-- Evaluation on the entire face, retaining every free variable. -/
def face : MvPolynomial (Option I) A →ₐ[A] MvPolynomial I A :=
  aeval (fun j => Option.elim j 0 X)

namespace FactorTest

/-- A monomial after removing the prescribed power of time from its perturbation. -/
def term (b : I → A) (v : ℕ) (m : I →₀ ℕ) (c : A) : MvPolynomial (Option I) A :=
  C c * X none ^ (m.degree - v) *
    ∏ i ∈ m.support, (C (b i) + X none * X (some i)) ^ m i

/-- Each perturbed monomial contains the required power of time. -/
lemma mul_term (b : I → A) (v : ℕ) (m : I →₀ ℕ) (c : A) (hv : v ≤ m.degree) :
    aeval (perturb b) (monomial m c) = X none ^ v * term b v m c := by
  classical
  have hp (i : I) : perturb b i =
      X none * (C (b i) + X none * X (some i)) := by
    simp only [perturb, pow_two, mul_add, mul_assoc]
  rw [aeval_monomial, algebraMap_eq, Finsupp.prod]
  simp_rw [hp, mul_pow]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_apply]
  simp only [term]
  conv_lhs => rw [← Nat.add_sub_of_le hv, pow_add]
  ac_rfl

/-- On the full time-zero face only monomials of exactly the prescribed degree survive. -/
lemma face_term (b : I → A) (v : ℕ) (m : I →₀ ℕ) (c : A) (hv : v ≤ m.degree) :
    face (term b v m c) = if m.degree = v then C (eval b (monomial m c)) else 0 := by
  classical
  by_cases h : m.degree = v
  · simp [term, face, h, eval_monomial, Finsupp.prod, map_prod]
  · have hpos : m.degree - v ≠ 0 := Nat.ne_of_gt (Nat.sub_pos_of_lt (lt_of_le_of_ne hv
      (Ne.symm h)))
    simp [term, face, h, hpos]

end FactorTest

/-- The test has already been translated by the central coefficient vector.
Its initial homogeneous form at the smoothing direction is a unit. -/
theorem factor_test (P : MvPolynomial I A) (b : I → A) (v : ℕ)
    (hord : ∀ m ∈ P.support, v ≤ m.degree)
    (hunit : IsUnit (eval b (homogeneousComponent v P))) :
    ∃ F : MvPolynomial (Option I) A,
      aeval (perturb b) P = X none ^ v * F ∧
      face F = C (eval b (homogeneousComponent v P)) ∧ IsUnit (face F) := by
  classical
  let F : MvPolynomial (Option I) A :=
    ∑ m ∈ P.support, FactorTest.term b v m (P.coeff m)
  have hfactor : aeval (perturb b) P = X none ^ v * F := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m hm ↦ FactorTest.mul_term b v m (P.coeff m) (hord m hm)
  have hface : face F = C (eval b (homogeneousComponent v P)) := by
    simp only [F, map_sum, homogeneousComponent_apply, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro m hm
    rw [FactorTest.face_term b v m (P.coeff m) (hord m hm)]
    split_ifs <;> simp
  exact ⟨F, hfactor, hface, hface.symm ▸ hunit.map C⟩

end SectionConjecture.LogBound.PlaneAnchor
