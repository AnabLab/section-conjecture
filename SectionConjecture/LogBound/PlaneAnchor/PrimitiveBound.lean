import SectionConjecture.LogBound.PlaneAnchor.InfinityLift
import SectionConjecture.LogBound.PlaneAnchor.JacobianTop
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! # Bounding the degree of a primitive on an affine plane curve

Take a polynomial primitive of minimal total degree. If its Jacobian
has a representative of lower degree than predicted, the leading form
of the primitive vanishes modulo the equation at infinity. Subtract a
multiple of the full equation to decrease the degree. This uses only
separability at infinity and leaves the affine critical points unrestricted.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Adjoint

open MvPolynomial

private abbrev Poly₂ := MvPolynomial (Fin 2) ℂ

private theorem remove_top {P : Poly₂} {m : ℕ} (hm : 0 < m) (hp : P.totalDegree ≤ m) :
    (P - homogeneousComponent m P).totalDegree < m := by
  suffices (P - homogeneousComponent m P).totalDegree ≤ m - 1 by omega
  apply Finset.sup_le
  intro b hb
  change b.degree ≤ m - 1
  rw [mem_support_iff, coeff_sub, coeff_homogeneousComponent] at hb
  split_ifs at hb with he
  · exact False.elim (hb (sub_self _))
  · rw [sub_zero, ← mem_support_iff] at hb
    have h : b.degree ≤ m := (le_totalDegree hb).trans hp
    omega

private theorem top_dvd {F Q : Poly₂} {d k : ℕ} (hf : F.totalDegree = d)
    (hd : 0 < d) (h : (F * Q).totalDegree ≤ k) :
    homogeneousComponent d F ∣ homogeneousComponent k (F * Q) := by
  by_cases hq : Q = 0
  · simp [hq]
  have hF : F ≠ 0 := by
    intro he
    rw [he, totalDegree_zero] at hf
    omega
  rw [totalDegree_mul_of_isDomain hF hq, hf] at h
  refine ⟨homogeneousComponent (k - d) Q, ?_⟩
  rw [← top_mul hf.le (show Q.totalDegree ≤ k - d by omega),
    show d + (k - d) = k by omega]

private theorem smaller_rep {H F : Poly₂} {m d : ℕ} (hH : H.totalDegree = m)
    (hf : F.totalDegree = d) (hm : 0 < m) (hd : 0 < d)
    (Q : Poly₂) (hQ : homogeneousComponent m H = homogeneousComponent d F * Q) :
    (H - F * Q).totalDegree < m := by
  have h := remove_top hm hH.le
  have hne : homogeneousComponent m H ≠ 0 := by
    intro hz
    rw [hz, sub_zero, hH] at h
    exact (lt_irrefl m) h
  have hn : homogeneousComponent d F ≠ 0 := fun hz => hne (by rw [hQ, hz, zero_mul])
  have hn' : Q ≠ 0 := fun hz => hne (by rw [hQ, hz, mul_zero])
  have he := congrArg totalDegree hQ
  rw [totalDegree_mul_of_isDomain hn hn',
    (homogeneousComponent_isHomogeneous _ _).totalDegree hne,
    (homogeneousComponent_isHomogeneous _ _).totalDegree hn] at he
  rw [show H - F * Q = H - homogeneousComponent m H -
    (F - homogeneousComponent d F) * Q by rw [hQ]; ring]
  apply lt_of_le_of_lt (totalDegree_sub _ _)
  apply max_lt h
  apply lt_of_le_of_lt (totalDegree_mul _ _)
  have := remove_top hd hf.le
  omega

private theorem jacobian_top_divides {F H P : Poly₂} {d m : ℕ}
    (hf : F.totalDegree = d) (hH : H.totalDegree = m)
    (hd : 2 ≤ d) (hm : 0 < m) (hp : P.totalDegree < m + d - 2)
    (he : F ∣ pderiv 0 H * pderiv 1 F - pderiv 1 H * pderiv 0 F - P)
    (hu : IsUnit (AdjoinRoot.mk (atInfinity (homogeneousComponent d F))
      (Polynomial.derivative (atInfinity (homogeneousComponent d F))))) :
    atInfinity (homogeneousComponent d F) ∣ atInfinity (homogeneousComponent m H) := by
  obtain ⟨Q, hQ⟩ := he
  obtain ⟨hb, ht⟩ := top_jacobian hm (by omega : 0 < d) hH.le hf.le
  have hprod : (F * Q).totalDegree ≤ m + d - 2 := by
    rw [← hQ]
    exact (totalDegree_sub _ _).trans (max_le hb hp.le)
  have dv := top_dvd hf (by omega) hprod
  rw [← hQ, map_sub, homogeneousComponent_eq_zero _ _ hp, sub_zero, ht] at dv
  let f := atInfinity (homogeneousComponent d F)
  have hj : leadingJacobian f (homogeneousComponent d F) (homogeneousComponent m H) = 0 := by
    apply AdjoinRoot.mk_eq_zero.mpr
    exact map_dvd (MvPolynomial.aeval ![1, (Polynomial.X : Polynomial ℂ)]) dv
  rw [LeadingJacobian.leadingJacobian_eq f _ _ (homogeneousComponent_isHomogeneous d F)
    (homogeneousComponent_isHomogeneous m H) rfl, map_mul, map_mul, map_natCast,
    hu.mul_left_eq_zero] at hj
  have hn : IsUnit (m : ℂ) := isUnit_iff_ne_zero.mpr (by exact_mod_cast hm.ne')
  have hunit : IsUnit (m : AdjoinRoot f) := by
    simpa using hn.map (algebraMap ℂ (AdjoinRoot f))
  exact AdjoinRoot.mk_eq_zero.mp (hunit.mul_right_eq_zero.mp hj)

/-- In the presence of a full-degree squarefree polynomial at infinity,
a numerator of degree at most `N + d - 2` admits a polynomial primitive
modulo the equation only if it admits one of degree at most `N`. -/
theorem bounded_plane_primitive {F P : MvPolynomial (Fin 2) ℂ} {d N : ℕ}
    (hf : F.totalDegree = d) (hd : 2 ≤ d)
    (hd' : (atInfinity (homogeneousComponent d F)).natDegree = d)
    (hu : IsUnit (AdjoinRoot.mk (atInfinity (homogeneousComponent d F))
      (Polynomial.derivative (atInfinity (homogeneousComponent d F)))))
    (hp : P.totalDegree ≤ N + d - 2)
    (h : ∃ H, F ∣ pderiv 0 H * pderiv 1 F - pderiv 1 H * pderiv 0 F - P) :
    ∃ H : MvPolynomial (Fin 2) ℂ, H.totalDegree ≤ N ∧
      F ∣ pderiv 0 H * pderiv 1 F - pderiv 1 H * pderiv 0 F - P := by
  classical
  let T (m : ℕ) := ∃ H : Poly₂, H.totalDegree = m ∧
    F ∣ pderiv 0 H * pderiv 1 F - pderiv 1 H * pderiv 0 F - P
  have ex : ∃ m, T m := by
    obtain ⟨H, hH⟩ := h
    exact ⟨_, H, rfl, hH⟩
  obtain ⟨H, hH, he⟩ := Nat.find_spec ex
  refine ⟨H, ?_, he⟩
  by_contra! hg
  have hm : 0 < Nat.find ex := by omega
  have dv := jacobian_top_divides hf hH hd hm (show P.totalDegree < Nat.find ex + d - 2 by omega)
    he hu
  obtain ⟨Q, hQ, _⟩ := infinity_lift (homogeneousComponent_isHomogeneous _ _)
    (homogeneousComponent_isHomogeneous _ _) hd' dv
  apply Nat.find_min ex (smaller_rep hH hf hm (by omega) Q hQ)
  refine ⟨H - F * Q, rfl, ?_⟩
  obtain ⟨B, hb⟩ := he
  refine ⟨B - (pderiv 0 Q * pderiv 1 F - pderiv 1 Q * pderiv 0 F), ?_⟩
  rw [map_sub, map_sub, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, smul_eq_mul, mul_sub F B, ← hb]
  ring

/-- On reduced representatives with zero constant term, the exact columns
are injective and independent of every column of degree at most `d - 2`.
This applies on a reducible central fibre as well as on the smooth locus. -/
theorem exact_low_disjoint {F H P : MvPolynomial (Fin 2) ℂ} {d : ℕ}
    (hf : F.totalDegree = d) (hd : 2 ≤ d)
    (hd' : (atInfinity (homogeneousComponent d F)).natDegree = d)
    (hu : IsUnit (AdjoinRoot.mk (atInfinity (homogeneousComponent d F))
      (Polynomial.derivative (atInfinity (homogeneousComponent d F)))))
    (ρ : MvPolynomial (Fin 2) ℂ →ₗ[ℂ] MvPolynomial (Fin 2) ℂ)
    (bound : ∀ A, (ρ A).totalDegree ≤ A.totalDegree)
    (kill : ∀ A, ρ A = 0 ↔ F ∣ A)
    (fixed : ρ H = H) (hc : H.coeff 0 = 0) (hp : P.totalDegree ≤ d - 2)
    (he : F ∣ pderiv 0 H * pderiv 1 F - pderiv 1 H * pderiv 0 F - P) :
    H = 0 ∧ P = 0 := by
  have h0 : H.totalDegree = 0 := by
    by_contra h
    have hm := Nat.pos_of_ne_zero h
    have dv := jacobian_top_divides hf rfl hd hm
      (show P.totalDegree < H.totalDegree + d - 2 by omega) he hu
    obtain ⟨Q, hQ, _⟩ := infinity_lift (homogeneousComponent_isHomogeneous _ _)
      (homogeneousComponent_isHomogeneous _ _) hd' dv
    have hs := smaller_rep rfl hf hm (by omega) Q hQ
    have hb := (bound (H - F * Q)).trans_lt hs
    rw [map_sub, fixed, (kill _).mpr (dvd_mul_right _ _), sub_zero] at hb
    exact (lt_irrefl _) hb
  have hz := totalDegree_eq_zero_iff_eq_C.mp h0
  rw [hc, map_zero] at hz
  refine ⟨hz, ?_⟩
  simp only [hz, map_zero, zero_mul, sub_zero, zero_sub, dvd_neg] at he
  obtain ⟨Q, rfl⟩ := he
  by_cases hQ : Q = 0
  · rw [hQ, mul_zero]
  have hF : F ≠ 0 := by
    intro h
    rw [h, totalDegree_zero] at hf
    omega
  rw [totalDegree_mul_of_isDomain hF hQ, hf] at hp
  omega

end SectionConjecture.LogBound.PlaneAnchor.Adjoint
