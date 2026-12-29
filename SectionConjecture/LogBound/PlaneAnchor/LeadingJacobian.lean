import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Leading Jacobian columns of a plane curve

This file proves the homogeneous Jacobian identity, its reduced vanishing criterion,
and the completed basis of leading columns from C2.3 and C2.7 of the plane construction
for issue #2721, as specified in issue #3318.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Adjoint

open Polynomial

variable {R : Type*} [CommRing R]

/-- Restrict a homogeneous part to (x,y) = (1,z). -/
def atInfinity (P : MvPolynomial (Fin 2) R) : R[X] :=
  MvPolynomial.aeval ![1, (X : R[X])] P

/-- Class of H_x F_y - H_y F_x on the leading homogeneous block. -/
def leadingJacobian (f : R[X]) (F H : MvPolynomial (Fin 2) R) : AdjoinRoot f :=
  AdjoinRoot.mk f (atInfinity
    (MvPolynomial.pderiv 0 H * MvPolynomial.pderiv 1 F -
      MvPolynomial.pderiv 1 H * MvPolynomial.pderiv 0 F))

namespace LeadingJacobian

/-- Specializing the second partial derivative gives the univariate derivative. -/
lemma atInfinity_pderiv_one (P : MvPolynomial (Fin 2) R) :
    atInfinity (MvPolynomial.pderiv 1 P) = derivative (atInfinity P) := by
  unfold atInfinity
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P i hP =>
    fin_cases i <;> simp [MvPolynomial.pderiv_X, derivative_mul, hP]
    ring

/-- Euler's identity on the chart `(1,z)`. -/
lemma atInfinity_euler (P : MvPolynomial (Fin 2) R) {n : ℕ}
    (hP : P.IsHomogeneous n) :
    atInfinity (MvPolynomial.pderiv 0 P) + X * derivative (atInfinity P) =
      (n : R[X]) * atInfinity P := by
  have h := congrArg (MvPolynomial.aeval ![1, (X : R[X])]) hP.sum_X_mul_pderiv
  rw [← atInfinity_pderiv_one]
  simpa [Fin.sum_univ_two, atInfinity, nsmul_eq_mul] using h

/-- The leading Jacobian is multiplication by `m f'` in the quotient by `f`. -/
lemma leadingJacobian_eq (f : R[X]) (F H : MvPolynomial (Fin 2) R) {n m : ℕ}
    (hF : F.IsHomogeneous n) (hH : H.IsHomogeneous m) (hchart : atInfinity F = f) :
    leadingJacobian f F H =
      AdjoinRoot.mk f ((m : R[X]) * atInfinity H * derivative f) := by
  have hF0 : atInfinity (MvPolynomial.pderiv 0 F) =
      (n : R[X]) * f - X * derivative f := by
    simpa [hchart] using eq_sub_of_add_eq (atInfinity_euler F hF)
  have hH0 := eq_sub_of_add_eq (atInfinity_euler H hH)
  have hpoly : atInfinity
      (MvPolynomial.pderiv 0 H * MvPolynomial.pderiv 1 F -
        MvPolynomial.pderiv 1 H * MvPolynomial.pderiv 0 F) =
      (m : R[X]) * atInfinity H * derivative f -
        (n : R[X]) * derivative (atInfinity H) * f := by
    simp only [atInfinity, map_sub, map_mul]
    change atInfinity (MvPolynomial.pderiv 0 H) * atInfinity (MvPolynomial.pderiv 1 F) -
      atInfinity (MvPolynomial.pderiv 1 H) * atInfinity (MvPolynomial.pderiv 0 F) = _
    rw [hF0, hH0, atInfinity_pderiv_one, atInfinity_pderiv_one, hchart]
    simp only [atInfinity]
    ring
  unfold leadingJacobian
  simp only [hpoly, map_sub, map_mul, AdjoinRoot.mk_self, mul_zero, sub_zero]

end LeadingJacobian

/-- For any primitive degree m invertible in R, complete the leading
exact columns by the missing powers times m f'. -/
theorem leading_jacobian (f : R[X]) (hf : f.Monic)
    (F : MvPolynomial (Fin 2) R) (hF : F.IsHomogeneous f.natDegree)
    (hchart : atInfinity F = f) (hsep : IsUnit (AdjoinRoot.mk f (derivative f)))
    (m : ℕ) (hm : IsUnit (m : R)) :
    (∀ H : MvPolynomial (Fin 2) R, H.IsHomogeneous m →
      leadingJacobian f F H = AdjoinRoot.mk f ((m : R[X]) * atInfinity H * derivative f) ∧
      ((atInfinity H).natDegree < f.natDegree →
        (leadingJacobian f F H = 0 ↔ atInfinity H = 0))) ∧
    ∃ e : Module.Basis (Fin f.natDegree) R (AdjoinRoot f), ∀ i : Fin f.natDegree,
      e i = if i.val ≤ m then
        leadingJacobian f F (MvPolynomial.X 0 ^ (m - i.val) * MvPolynomial.X 1 ^ i.val)
      else
        AdjoinRoot.mk f ((m : R[X]) * X ^ i.val * derivative f) := by
  have hu : IsUnit ((m : AdjoinRoot f) * AdjoinRoot.mk f (derivative f)) :=
    (hm.map (algebraMap R (AdjoinRoot f))).mul hsep
  constructor
  · intro H hH
    have hj := LeadingJacobian.leadingJacobian_eq f F H hF hH hchart
    refine ⟨hj, ?_⟩
    intro hdeg
    rw [hj]
    have hmul : AdjoinRoot.mk f ((m : R[X]) * atInfinity H * derivative f) =
        ((m : AdjoinRoot f) * AdjoinRoot.mk f (derivative f)) *
          AdjoinRoot.mk f (atInfinity H) := by
      simp only [map_mul, map_natCast]
      ring
    rw [hmul, hu.mul_right_eq_zero]
    constructor
    · intro hz
      by_contra hn
      exact AdjoinRoot.mk_ne_zero_of_natDegree_lt hf hn hdeg hz
    · intro hz
      rw [hz, map_zero]
  · obtain ⟨u, hu⟩ := hu
    let b : Module.Basis (Fin f.natDegree) R (AdjoinRoot f) :=
      (AdjoinRoot.powerBasis' hf).basis
    have hb (i : Fin f.natDegree) : b i = AdjoinRoot.root f ^ i.val :=
      (AdjoinRoot.powerBasis' hf).basis_eq_pow i
    refine ⟨b.map (Units.mulLeftLinearEquiv R (AdjoinRoot f) u), ?_⟩
    intro i
    rw [Module.Basis.map_apply, Units.mulLeftLinearEquiv_apply, hb, hu]
    have he : ((m : AdjoinRoot f) * AdjoinRoot.mk f (derivative f)) *
        AdjoinRoot.root f ^ i.val =
        AdjoinRoot.mk f ((m : R[X]) * X ^ i.val * derivative f) := by
      simp only [map_mul, map_pow, map_natCast, AdjoinRoot.mk_X]
      ring
    rw [he]
    split_ifs with hi
    · have hmon : (MvPolynomial.X 0 ^ (m - i.val) *
          MvPolynomial.X 1 ^ i.val : MvPolynomial (Fin 2) R).IsHomogeneous m := by
        simpa only [Nat.sub_add_cancel hi] using
          (MvPolynomial.isHomogeneous_X_pow (R := R) (0 : Fin 2) (m - i.val)).mul
            (MvPolynomial.isHomogeneous_X_pow (R := R) (1 : Fin 2) i.val)
      rw [LeadingJacobian.leadingJacobian_eq f F _ hF hmon hchart]
      simp [atInfinity]
    · rfl

end SectionConjecture.LogBound.PlaneAnchor.Adjoint
