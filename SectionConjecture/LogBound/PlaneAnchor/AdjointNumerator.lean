import SectionConjecture.LogBound.PlaneAnchor.AdjointAffine
import SectionConjecture.LogBound.PlaneAnchor.AdjointHomogenize
import SectionConjecture.LogBound.PlaneAnchor.AdjointSplit
import SectionConjecture.LogBound.PlaneAnchor.AdjointWeight

/-!
# Numerators of the second half of the plane frame

The computation on Y = 1 is polynomial. Homogenize the cleared numerator
before restricting to the two opens of the geometric cover. In particular
no inverse of Y occurs on either open, or on their overlap.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Adjoint

open MvPolynomial

variable {A : Type} [CommRing A] {a b d : ℕ}

/-- The homogeneous splitting for the primitive Y^(a+b) / (X^a Z^b).
The coordinates numbered 0,1,2 are Y,Z,X. -/
structure Numerators (F : MvPolynomial (Fin 3) A) (d a b : ℕ) where
  Q : MvPolynomial (Fin 3) A
  L : MvPolynomial (Fin 3) A
  R : MvPolynomial (Fin 3) A
  hQ : Q.IsHomogeneous (a + b - 1)
  hL : L.IsHomogeneous (d + b - 2)
  hR : R.IsHomogeneous (d + a - 2)
  split : X 0 ^ (a + b - 1) *
      ((b : MvPolynomial (Fin 3) A) * X 2 * pderiv 2 F -
        (a : MvPolynomial (Fin 3) A) * X 1 * pderiv 1 F) - F * Q =
    X 2 ^ (a + 1) * L + X 1 ^ (b + 1) * R

/-- Specialize previously chosen numerators. The two charts use one
choice before varying the coefficient homomorphism. -/
def Numerators.specialize {B : Type} [CommRing B] {F : MvPolynomial (Fin 3) A}
    (N : Numerators F d a b) (φ : A →+* B) : Numerators (map φ F) d a b where
  Q := map φ N.Q
  L := map φ N.L
  R := map φ N.R
  hQ := N.hQ.map φ
  hL := N.hL.map φ
  hR := N.hR.map φ
  split := by
    simpa only [map_sub, map_add, map_mul, map_pow, map_natCast, map_X, pderiv_map]
      using congrArg (map φ) N.split

private theorem mul_degree {G : MvPolynomial (Fin 3) A} (hd : 0 < d)
    (h : G.IsHomogeneous d) (i : Fin 3) (m : ℕ) :
    ((m : MvPolynomial (Fin 3) A) * X i * pderiv i G).IsHomogeneous d := by
  have hx : ((m : MvPolynomial (Fin 3) A) * X i).IsHomogeneous 1 := by
    simpa only [map_natCast] using (isHomogeneous_C_mul_X (m : A) i)
  simpa only [show 1 + (d - 1) = d by omega] using hx.mul (h.pderiv (i := i))

private theorem y_chart_value (F : MvPolynomial (Fin 3) A) :
    constantCoeff (eval₂Hom C ![1, X 1, X 0] F : MvPolynomial (Fin 2) A) =
      eval ![1, 0, 0] F := by
  have he : (constantCoeff : MvPolynomial (Fin 2) A →+* A).comp
      (eval₂Hom C ![1, X 1, X 0]) = eval ![1, 0, 0] := by
    ext i
    · simp
    · fin_cases i <;> simp
  exact DFunLike.congr_fun he F

/-- Obtain the two polynomial numerators over the coefficient ring.
Only the leading coefficient in Y must be inverted. -/
theorem numerators [Algebra ℚ A] (ha : 0 < a) (hb : 0 < b) (hd : 3 ≤ d)
    {F : MvPolynomial (Fin 3) A} (hF : F.IsHomogeneous d)
    (h : IsUnit (eval ![1, 0, 0] F)) : Nonempty (Numerators F d a b) := by
  let v : Fin 3 → MvPolynomial (Fin 2) A := ![1, X 1, X 0]
  let E := eval₂Hom C v
  have unit : IsUnit (constantCoeff (E F)) := by
    rw [show constantCoeff (E F) = _ from y_chart_value F]
    exact h
  obtain ⟨Q, hQ, away⟩ := adjoint_weight (E F) unit ha hb
  obtain ⟨q, ⟨dq, eq⟩, -⟩ := homogenize_y (d := a + b - 1) Q (by omega)
  let H := X 0 ^ (a + b - 1) *
      ((b : MvPolynomial (Fin 3) A) * X 2 * pderiv 2 F -
        (a : MvPolynomial (Fin 3) A) * X 1 * pderiv 1 F) - F * q
  have dh : H.IsHomogeneous (d + a + b - 1) := by
    have hl := (isHomogeneous_X_pow 0 (a + b - 1)).mul
      ((mul_degree (by omega) hF 2 b).sub (mul_degree (by omega) hF 1 a))
    rw [show a + b - 1 + d = d + a + b - 1 by omega] at hl
    have hr := hF.mul dq
    rw [show d + (a + b - 1) = d + a + b - 1 by omega] at hr
    exact hl.sub hr
  have bound : (E H).totalDegree ≤ d + a + b - 1 := by
    apply affine_bound dh
    intro i
    fin_cases i <;> simp [v] <;> exact (isHomogeneous_X _ _).totalDegree_le
  have eh : E H = (b : MvPolynomial (Fin 2) A) * X 0 * pderiv 0 (E F) -
      (a : MvPolynomial (Fin 2) A) * X 1 * pderiv 1 (E F) - E F * Q := by
    have e₁ := affine_partial F v 1 1 (by intro i; fin_cases i <;> simp [v, pderiv_X])
    have e₂ := affine_partial F v 2 0 (by intro i; fin_cases i <;> simp [v, pderiv_X])
    change E q = Q at eq
    simp only [H, map_sub, map_mul, map_pow, map_natCast, eq]
    rw [show pderiv 0 (E F) = _ from e₂, show pderiv 1 (E F) = _ from e₁]
    simp [E, v]
  obtain ⟨L, R, id, dL, dR, -⟩ := adjoint_split ha hb hd (E H) bound (eh.symm ▸ away)
  obtain ⟨l, ⟨dl, el⟩, -⟩ := homogenize_y L dL
  obtain ⟨r, ⟨dr, er⟩, -⟩ := homogenize_y R dR
  refine ⟨q, l, r, dq, dl, dr, ?_⟩
  apply (homogenize_y (E H) bound).unique ⟨dh, rfl⟩
  constructor
  · have hl := (isHomogeneous_X_pow 2 (a + 1)).mul dl
    have hr := (isHomogeneous_X_pow 1 (b + 1)).mul dr
    rw [show a + 1 + (d + b - 2) = d + a + b - 1 by omega] at hl
    rw [show b + 1 + (d + a - 2) = d + a + b - 1 by omega] at hr
    exact hl.add hr
  · simp only [map_add, map_mul, map_pow, el, er, eval₂Hom_X']
    exact id.symm

end SectionConjecture.LogBound.PlaneAnchor.Adjoint
