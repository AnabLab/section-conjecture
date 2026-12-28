import SectionConjecture.LogBound.PlaneAnchor.PrimitiveBound

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Adjoint

open MvPolynomial

/-- A leading-degree test for affine representatives modulo the plane
equation. At every degree the indicated powers have a common unit factor.
There is no smoothness assumption at the finite points of the plane. -/
theorem adjoint_triangle {ι : Type} [Fintype ι] {d : ℕ} (hd : 0 < d)
    (F : MvPolynomial (Fin 2) ℂ) (hF : F.totalDegree = d)
    (g : Polynomial ℂ) (hg : atInfinity (homogeneousComponent d F) = g)
    (hdeg : g.natDegree = d) (A : ι → MvPolynomial (Fin 2) ℂ)
    (m j : ι → ℕ) (hj : ∀ i, j i < d) (hinj : Function.Injective fun i => (m i, j i))
    (u : ℕ → AdjoinRoot g) (hu : ∀ k, IsUnit (u k))
    (bound : ∀ i, (A i).totalDegree ≤ m i)
    (top : ∀ i, AdjoinRoot.mk g (atInfinity (homogeneousComponent (m i) (A i))) =
      u (m i) * AdjoinRoot.mk g (Polynomial.X ^ j i))
    (c : ι → ℂ) (dvd : F ∣ ∑ i, c i • A i) : ∀ i, c i = 0 := by
  classical
  by_contra! h
  obtain ⟨i, hi⟩ := h
  let s := Finset.univ.filter fun l => c l ≠ 0
  obtain ⟨r, hr, hmax⟩ := Finset.exists_max_image s m ⟨i, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hi⟩⟩
  let k := m r
  have max_deg (l : ι) (hl : c l ≠ 0) : m l ≤ k :=
    hmax l (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩)
  have deg : (∑ l, c l • A l).totalDegree ≤ k := by
    refine totalDegree_finsetSum_le fun l _ => ?_
    by_cases hl : c l = 0
    · simp [hl]
    exact (totalDegree_smul_le _ _).trans ((bound l).trans (max_deg l hl))
  -- The degree-k part of the relation vanishes in the quotient at infinity.
  let L : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] AdjoinRoot g :=
    (AdjoinRoot.mkₐ g).comp (aeval ![1, (Polynomial.X : Polynomial ℂ)])
  have hL : L (homogeneousComponent d F) = 0 := by
    change AdjoinRoot.mk g (atInfinity _) = 0
    rw [hg, AdjoinRoot.mk_self]
  have zero : L (homogeneousComponent k (∑ l, c l • A l)) = 0 := by
    obtain ⟨Q, hQ⟩ := dvd
    rw [hQ] at deg ⊢
    by_cases hq : Q = 0
    · simp [hq]
    have hf : F ≠ 0 := fun h => by simp [h, hd.ne] at hF
    rw [totalDegree_mul_of_isDomain hf hq, hF] at deg
    rw [show homogeneousComponent k (F * Q) =
        homogeneousComponent d F * homogeneousComponent (k - d) Q by
      simpa only [show d + (k - d) = k by omega] using
        top_mul hF.le (show Q.totalDegree ≤ k - d by omega), map_mul, hL, zero_mul]
  have hg0 : g ≠ 0 := by
    intro h
    simp [h, hd.ne] at hdeg
  let B := AdjoinRoot.powerBasis hg0
  let e (l : ι) : Fin B.dim := ⟨j l, by simpa [B, hdeg] using hj l⟩
  obtain ⟨w, hw⟩ := hu k
  -- Cancel the common unit before reading the j r coordinate of the power basis.
  let read := B.basis.coord (e r)
  have leading (l : ι) (hm : m l = k) :
      (↑w⁻¹ : AdjoinRoot g) * L (homogeneousComponent k (A l)) = B.basis (e l) := by
    change _ * AdjoinRoot.mk g (atInfinity (homogeneousComponent k (A l))) = _
    have ht := top l
    rw [hm, ← hw, map_pow, AdjoinRoot.mk_X] at ht
    rw [ht, Units.inv_mul_cancel_left, B.basis_eq_pow]
    rfl
  have test := congrArg (fun z => read ((↑w⁻¹ : AdjoinRoot g) * z)) zero
  simp only [map_sum, map_smul, Finset.mul_sum, mul_smul_comm, mul_zero, map_zero] at test
  rw [Finset.sum_eq_single r] at test
  · rw [leading r rfl] at test
    apply (Finset.mem_filter.mp hr).2
    simpa only [read, Module.Basis.coord_apply, Module.Basis.repr_self_apply, ite_true,
      smul_eq_mul, mul_one] using test
  · intro l _ hl
    by_cases hcl : c l = 0
    · simp [hcl]
    rcases (max_deg l hcl).eq_or_lt with hm | hm
    · have hne : e l ≠ e r := fun he => hl (hinj (Prod.ext hm (congrArg Fin.val he)))
      rw [leading l hm]
      simp only [read, Module.Basis.coord_apply, Module.Basis.repr_self_apply, ite_eq_right hne,
        smul_zero]
    · rw [homogeneousComponent_eq_zero _ _ ((bound l).trans_lt hm)]
      simp
  · simp

end SectionConjecture.LogBound.PlaneAnchor.Adjoint
