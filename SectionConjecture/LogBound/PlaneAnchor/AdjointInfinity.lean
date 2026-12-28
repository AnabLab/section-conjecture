import SectionConjecture.LogBound.PlaneAnchor.AdjointTransition

/-!
# High columns at infinity

Compute the top block in the quotient by the equation at infinity.
This uses the split before restricting to the finite part of the plane.
No smoothness of the affine curve is needed.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Adjoint

open MvPolynomial

variable {A : Type} [CommRing A] {F : MvPolynomial (Fin 3) A} {d a b : ℕ}

/-- Restrict in the order Y,Z,X to the line at infinity, in the X chart. -/
def far : MvPolynomial (Fin 3) A →+* Polynomial A :=
  eval₂Hom Polynomial.C ![Polynomial.X, 0, 1]

theorem far_partial (H : MvPolynomial (Fin 3) A) :
    far (pderiv 0 H) = Polynomial.derivative (far H) := by
  unfold far
  induction H using MvPolynomial.induction_on with
  | C z => simp
  | add P Q e f => simp only [map_add, e, f]
  | mul_X P i e =>
    simp at e
    fin_cases i <;> simp [pderiv_X, Polynomial.derivative_mul, e]
    ring

theorem Numerators.far_high (N : Numerators F d a b)
    (hF : F.IsHomogeneous d) (ha : 0 < a) :
    AdjoinRoot.mk (far F) (far (-N.L)) =
      (b : AdjoinRoot (far F)) * AdjoinRoot.mk (far F) (far F).derivative *
        AdjoinRoot.mk (far F) (Polynomial.X ^ (a + b)) := by
  let E := (AdjoinRoot.mk (far F)).comp far
  let z := AdjoinRoot.mk (far F) Polynomial.X
  have e0 : E (X 0) = z := by
    change AdjoinRoot.mk (far F) (far (X 0)) = z
    exact congrArg (AdjoinRoot.mk (far F)) (eval₂Hom_X' Polynomial.C ![Polynomial.X, 0, 1] 0)
  have e1 : E (X 1) = 0 := by
    change AdjoinRoot.mk (far F) (far (X 1)) = 0
    rw [show far (X 1 : MvPolynomial (Fin 3) A) = 0 from
      eval₂Hom_X' Polynomial.C ![Polynomial.X, 0, 1] 1, map_zero]
  have e2 : E (X 2) = 1 := by
    change AdjoinRoot.mk (far F) (far (X 2)) = 1
    rw [show far (X 2 : MvPolynomial (Fin 3) A) = 1 from
      eval₂Hom_X' Polynomial.C ![Polynomial.X, 0, 1] 2, map_one]
  have eq : E F = 0 := AdjoinRoot.mk_self
  have e := congrArg E hF.sum_X_mul_pderiv
  simp only [Fin.sum_univ_three, map_add, map_mul, e0, e1, e2, map_nsmul, eq,
    smul_zero, zero_mul, one_mul, add_zero] at e
  have s := congrArg E N.split
  simp only [map_sub, map_add, map_mul, map_pow, map_natCast, e0, e1, e2, eq,
    zero_mul, mul_zero, mul_one, sub_zero, one_pow, one_mul, zero_pow (Nat.succ_ne_zero b),
    add_zero] at s
  rw [← far_partial, map_pow]
  change E (-N.L) = b * E (pderiv 0 F) * z ^ (a + b)
  have pow : z ^ (a + b) = z ^ (a + b - 1) * z := by rw [← pow_succ, show a + b - 1 + 1 = a + b by omega]
  rw [map_neg, ← s, pow]
  linear_combination -(z ^ (a + b - 1) * (b : AdjoinRoot (far F))) * e

/-- The high affine column with its declared degree. -/
theorem Numerators.top (N : Numerators F d a b) (hF : F.IsHomogeneous d) (ha : 0 < a) :
    let P : MvPolynomial (Fin 2) A := eval₂Hom C ![X 1, 1, X 0] (-N.L)
    P.totalDegree ≤ d + b - 2 ∧
    AdjoinRoot.mk (far F) (atInfinity (homogeneousComponent (d + b - 2) P)) =
      (b : AdjoinRoot (far F)) * AdjoinRoot.mk (far F) (far F).derivative *
        AdjoinRoot.mk (far F) (Polynomial.X ^ (a + b)) := by
  refine ⟨affine_bound N.hL.neg _ ?_, ?_⟩
  · intro i
    fin_cases i <;> simp <;> exact (isHomogeneous_X _ _).totalDegree_le
  · rw [affine_leading N.hL.neg]
    exact N.far_high hF ha

end SectionConjecture.LogBound.PlaneAnchor.Adjoint
