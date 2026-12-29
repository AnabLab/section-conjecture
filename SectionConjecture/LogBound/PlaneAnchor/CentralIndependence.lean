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

/-- A linear functional vanishing on the monomials of degree at most `N`
vanishes on every polynomial of total degree at most `N`. -/
private theorem vanish_of_monomials (L : MvPolynomial (Fin 2) ℂ →ₗ[ℂ] ℂ) {N : ℕ}
    (hl : ∀ e : Fin 2 →₀ ℕ, e.degree ≤ N → L (monomial e 1) = 0)
    {P : MvPolynomial (Fin 2) ℂ} (hp : P.totalDegree ≤ N) : L P = 0 := by
  rw [P.as_sum, map_sum]
  refine Finset.sum_eq_zero fun e he => ?_
  have hm : monomial e (P.coeff e) = P.coeff e • monomial e (1 : ℂ) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hm, map_smul, hl e ((le_totalDegree he).trans hp), smul_zero]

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
  classical
  have hd : 3 ≤ d := W.hd
  have h₂ : 2 ≤ d := by omega
  have h₀ : 0 < d := by omega
  -- The specialized equation and the chosen splits of its adjoints.
  let c : Terms d → ℂ := (J.eval s).comp r.p.ψ ∘ W.a
  let F := form c
  have hinf : IsUnit (infinityTest c) := by
    have test := r.inf.map (J.eval s)
    rw [map_infinityTest] at test
    exact test
  let N := chosenSplits W.hd c hinf
  have hF : F.IsHomogeneous d := homogeneous c
  have good : goodInfinity F d := hinf
  have hfF : (r.face e).f s = dehom F := rfl
  have hcol : ∀ l, (r.face e).col s l = frameColumn N (e l) := fun l =>
    frameColumn_natural W.hd (r.p.ψ ∘ W.a) r.inf c hinf (J.eval s) (fun _ => rfl) (e l)
  -- The infinity tests and the functionals of the adjoint matrix.
  unfold goodInfinity at good
  obtain ⟨top, res⟩ := IsUnit.mul_iff.mp good
  obtain ⟨hf, hc, dg, unit⟩ := Adjoint.adjoint_degree h₀ F hF top.ne_zero
  have hf : (dehom F).totalDegree = d := hf
  have lead : Adjoint.atInfinity (homogeneousComponent d (dehom F)) = Adjoint.far F :=
    Adjoint.affine_leading hF
  have hd' : (Adjoint.atInfinity (homogeneousComponent d (dehom F))).natDegree = d := by
    rw [lead]
    exact dg
  have hu : IsUnit (AdjoinRoot.mk (Adjoint.atInfinity (homogeneousComponent d (dehom F)))
      (Polynomial.derivative (Adjoint.atInfinity (homogeneousComponent d (dehom F))))) := by
    rw [lead]
    exact unit res
  obtain ⟨ρ, hρ⟩ := adjoint_reduction h₀ (dehom F) hf.le hc
  obtain ⟨e'⟩ := square_size (n := FrameLabels d) h₂ (le_refl d) (by
    unfold FrameLabels
    rw [Fintype.card_sum, ← two_mul, twice_card_adjoints d hd])
  obtain ⟨L, left, mult, exactCol⟩ :=
    hρ.functionals_of_det h₂ h₀ hf (frame_bound N hF) e'
      (adjoint_det N hd hF hf dg (unit res) hρ e')
  -- The combined numerator is the combination of the frame columns by `W v`.
  let w := Z.W.map (J.eval s) *ᵥ v
  let b : FrameLabels d → ℂ := fun j => w (e.symm j)
  let D' := ∑ k, MvPolynomial.C (v k) * MvPolynomial.map (J.eval s) (Z.D k)
  have hw : ∑ l, MvPolynomial.C (w l) * (r.face e).col s l =
      ∑ k, MvPolynomial.C (v k) *
        ∑ l, MvPolynomial.C (J.eval s (Z.W l k)) * (r.face e).col s l := by
    simp only [w, Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hP : ∑ l, MvPolynomial.C (w l) * (r.face e).col s l =
      ∑ j, b j • frameColumn N j := by
    rw [← e.sum_comp (fun j => b j • frameColumn N j)]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hcol, smul_eq_C_mul]
    simp [b]
  have comb : combineAt s v Z.P * pderiv 1 ((r.face e).f s) -
      combineAt s v Z.Q * pderiv 0 ((r.face e).f s) =
      ∑ l, MvPolynomial.C (w l) * (r.face e).col s l - (r.face e).f s * D' := by
    rw [hw]
    simp only [Z.eqn s, combineAt, D', smul_eq_C_mul, Finset.sum_mul, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have key : dehom F ∣ pderiv 0 R * pderiv 1 (dehom F) - pderiv 1 R * pderiv 0 (dehom F) -
      ∑ j, b j • frameColumn N j := by
    rw [← hfF, ← hP]
    have h1 := dvd_sub rel (dvd_mul_right ((r.face e).f s) D')
    rw [comb] at h1
    convert h1 using 1
    ring
  -- Reduce the primitive and apply the functionals.
  have hp : (∑ j, b j • frameColumn N j).totalDegree ≤ d + d - 2 :=
    totalDegree_finsetSum_le fun j _ => (totalDegree_smul_le _ _).trans (frame_bound N hF j)
  obtain ⟨Bp, hb, Q, hQ⟩ := Adjoint.bounded_plane_primitive hf h₂ hd' hu hp ⟨R, key⟩
  have hq : Q.totalDegree ≤ d - 2 := by
    by_cases hz : Q = 0
    · simp [hz]
    have hF0 : dehom F ≠ 0 := by
      intro h0
      rw [h0, totalDegree_zero] at hf
      omega
    have hh : (dehom F * Q).totalDegree ≤ d + d - 2 := by
      rw [← hQ]
      exact (totalDegree_sub _ _).trans
        (max_le (Adjoint.top_jacobian h₀ h₀ hb hf.le).1 hp)
    rw [totalDegree_mul_of_isDomain hF0 hz, hf] at hh
    omega
  have hzero : ∀ j, b j = 0 := by
    intro j
    have hm : L j (dehom F * Q) = 0 :=
      vanish_of_monomials ((L j).comp (LinearMap.mul ℂ _ (dehom F))) (mult j) hq
    have ht : L j (tangentNumerator (dehom F) Bp) = 0 :=
      vanish_of_monomials ((L j).comp (tangentNumerator (dehom F))) (exactCol j) hb
    rw [← hQ, map_sub, sub_eq_zero] at hm
    have hz : L j (∑ j, b j • frameColumn N j) = 0 := hm.symm.trans ht
    rw [map_sum, Finset.sum_eq_single j] at hz
    · simpa [left] using hz
    · intro i _ hi
      simp [left, hi]
    · simp
  apply Z.inj s
  rw [Matrix.mulVec_zero]
  funext l
  simpa [b, w] using hzero (e l)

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
