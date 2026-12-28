import SectionConjecture.LogBound.PlaneAnchor.MonicPlaneReduction
import SectionConjecture.LogBound.PlaneAnchor.ReducedRows

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneTest

open MvPolynomial PlaneAnchor.Adjoint

/-- The projective equation has a nonzero pure ordinate term, whose
coefficient need not be one. Keep the original equation in the Jacobian. -/
theorem adjoint_reduction {d : ℕ} (hd : 0 < d)
    (F : MvPolynomial (Fin 2) ℂ) (hf : F.totalDegree ≤ d)
    (hc : F.coeff (Finsupp.single 1 d) ≠ 0) :
    ∃ ρ, Reduces F d ρ := by
  let c := F.coeff (Finsupp.single 1 d)
  let G := c⁻¹ • F
  let B := G - X 1 ^ d
  have hc' : c ≠ 0 := hc
  have hb : B.totalDegree ≤ d :=
    (totalDegree_sub _ _).trans (max_le
      ((totalDegree_smul_le _ _).trans hf) (totalDegree_X_pow _ _).le)
  have hcB : B.coeff (Finsupp.single 1 d) = 0 := by
    simp only [B, G, coeff_sub, coeff_smul, smul_eq_mul, coeff_X_pow]
    change c⁻¹ * c - 1 = 0
    rw [inv_mul_cancel₀ hc', sub_self]
  have hy : B.degreeOf 1 < d := by
    refine (degreeOf_lt_iff hd).2 fun m hm => ?_
    have hdegree : m.degree ≤ d := (le_totalDegree hm).trans hb
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at hdegree
    by_contra! hmd
    have hm0 : m 0 = 0 := by omega
    have hm1 : m 1 = d := by omega
    have hsingle : m = Finsupp.single 1 d := by
      ext i
      fin_cases i
      · simpa using hm0
      · simpa using hm1
    exact (mem_support_iff.mp hm) (hsingle.symm ▸ hcB)
  obtain ⟨ρ, hsmall, hbound, _, hfix, hker, hexact⟩ :=
    monic_plane_reduction hd B hy hb
  have hG : X (1 : Fin 2) ^ d + B = G := by simp [B]
  rw [hG] at hker hexact
  have hF : F = c • G := by
    dsimp [G]
    rw [smul_smul, mul_inv_cancel₀ hc', one_smul]
  have hassoc : Associated F G := by
    rw [hF, smul_eq_C_mul]
    exact associated_unit_mul_left G (C c) ((isUnit_iff_ne_zero.mpr hc').map C)
  have htan (H : MvPolynomial (Fin 2) ℂ) :
      tangentNumerator F H = c • tangentNumerator G H := by
    rw [hF]
    change pderiv 0 H * pderiv 1 (c • G) - pderiv 1 H * pderiv 0 (c • G) =
      c • (pderiv 0 H * pderiv 1 G - pderiv 1 H * pderiv 0 G)
    simp only [smul_eq_C_mul, pderiv_C_mul]
    ring
  refine ⟨ρ, ⟨hsmall, hbound, hfix, fun H => (hker H).trans hassoc.dvd_iff_dvd_left.symm, ?_⟩⟩
  intro H
  simp only [htan, map_smul]
  exact congrArg (c • ·) (hexact H)

end SectionConjecture.LogBound.PlaneTest
