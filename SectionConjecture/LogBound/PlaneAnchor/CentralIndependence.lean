import SectionConjecture.LogBound.PlaneAnchor.CentralPrimitive

/-!
# Independence on every restricted central fibre

A kernel vector on the cone gives one primitive on the normalization.
Its constant extension to the joining line descends to a polynomial.
The tangent derivative of that polynomial detects the original column
combination. All comparisons use the same mark and the original labels.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source

open AlgebraicGeometry CategoryTheory Matrix MvPolynomial Module PlaneEquation PlaneTest
open OAI.NumberTheory.Transcendence Cell PeriodBounds MarkedSystems GeometricFamilies Geo
open IncidenceSpread PeriodBounds.FlagInterpolation LimitWeight

variable {H J : Hall} {s₀ : H.Mark} {S : PlaneSpread H.A (H.loc s₀).toRingHom}
  {d : ℕ} {W : S.Source d}
  (r : W.Restriction J) {B : Type} [Fintype B] [DecidableEq B]
  [DecidableEq S.o] [DecidableEq S.a] (e : Rows S B ≃ FrameLabels d)
  (M : r.I.Marked) (U : AffinePart (r.face e)) {κ : Type} [Fintype κ]
  (Z : Numerators (r.face e) κ)

/-- Use Z.eqn and interchange the two sums. The tangent combination of P
and Q represents the combined numerator modulo f. Reindex by e and use
map_frameColumn. In the proof of adjoint_independent start directly with
the divisibility relation instead of using plane_relation_iff. Reduce R
by bounded_plane_primitive. The resulting exact columns are killed by
adjoint_detect, which uses only the infinity test. Finish by Z.inj. -/
theorem numerator_rank (s : J.Mark) (v : κ → ℂ) (R : MvPolynomial (Fin 2) ℂ)
    (rel : let f := (r.face e).f s
      f ∣ (pderiv 0 R * pderiv 1 f - pderiv 1 R * pderiv 0 f) -
        (combineAt s v Z.P * pderiv 1 f - combineAt s v Z.Q * pderiv 0 f)) :
    v = 0 := by
  sorry

/-- The same affine primitive supplies the value on the line and both
sides of every node. The descent step is applied before differentiation. -/
theorem independent_of_affine [Geo.Comparison] (T : Matrix M.c κ J.A)
    (h : Realizes M U Z T) (s : J.Mark) :
    Function.Injective (T.map (J.eval s)).mulVec := by
  change Function.Injective (T.map (J.eval s)).mulVecLin
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  let := U.ring s
  obtain ⟨u, c, hu, diff⟩ := h.primitive (s := s) v hv
  obtain ⟨red, chart, same, meet⟩ := joined_chart r e U s
    (finite_coords r e U s) (joining_image r e s) u c hu
  obtain ⟨ker, R, hR, hconst⟩ := chart.primitive u c same meet
  apply numerator_rank r e Z s v R
  refine chart.contract ker _ _ R ?_ ⟨c, hconst⟩ ?_
  · intro x
    simp only [combineAt, smul_eq_C_mul, map_sum, map_mul, Z.line, mul_zero,
      Finset.sum_const_zero]
  · rw [hR]
    exact diff

end SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source
