import SectionConjecture.LogBound.PlaneAnchor.ReducedRows

/-! # Exact columns and the d−1 columns used to adjust residues

The proof works on the singular central fibre. The residue columns are
the monomials of degree d−2, without a choice of ordering of the poles.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneTest

open MvPolynomial PlaneAnchor.Adjoint

variable {d N : ℕ} {F : MvPolynomial (Fin 2) ℂ}
    {ρ : MvPolynomial (Fin 2) ℂ →ₗ[ℂ] MvPolynomial (Fin 2) ℂ}

/-- Exponents of the column x^(d−2−j) y^j. -/
def residueExp (j : Fin (d - 1)) : Fin 2 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![d - 2 - j.val, j.val]

lemma residueExp_injective : Function.Injective (residueExp (d := d)) := by
  intro i j he
  exact Fin.ext (congrArg (fun e : Fin 2 →₀ ℕ => e 1) he)

lemma residueExp_degree (j : Fin (d - 1)) : (residueExp j).degree = d - 2 := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]
  change d - 2 - j.val + j.val = d - 2
  omega

/-- Use all nonconstant primitive monomials and all correction monomials. -/
abbrev AuxIndex (d N : ℕ) := Primitives d N ⊕ Fin (d - 1)

/-- Exact numerators and the complementary infinity columns on the same rows. -/
def auxColumn {R : Type} [CommRing R] (F : MvPolynomial (Fin 2) R) (d N : ℕ) :
    AuxIndex d N → MvPolynomial (Fin 2) R :=
  Sum.elim (fun e =>
    let H := monomial e.val (1 : R)
    pderiv 0 H * pderiv 1 F - pderiv 1 H * pderiv 0 F)
    (fun j => monomial (residueExp j) 1)

private lemma monomial_coeff {I : Type} [Fintype I] (e : I → Fin 2 →₀ ℕ)
    (he : Function.Injective e) (a : I → ℂ) (i : I) :
    (∑ j, monomial (e j) (a j)).coeff (e i) = a i := by
  classical
  simp only [coeff_sum, coeff_monomial, he.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private lemma mono_sum {I : Type} [Fintype I] (e : I → Fin 2 →₀ ℕ) (a : I → ℂ) :
    ∑ j, a j • monomial (e j) (1 : ℂ) = ∑ j, monomial (e j) (a j) := by
  simp only [smul_monomial, smul_eq_mul, mul_one]

/-- Independence of the two auxiliary families, before adjoining the
projective columns. In particular no extra constant is needed for the
joining line on the central fibre. -/
theorem Reduces.aux_independent (h : Reduces F d ρ)
    (hf : F.totalDegree = d) (hd : 2 ≤ d)
    (hd' : (atInfinity (homogeneousComponent d F)).natDegree = d)
    (hu : IsUnit (AdjoinRoot.mk (atInfinity (homogeneousComponent d F))
      (Polynomial.derivative (atInfinity (homogeneousComponent d F))))) (N : ℕ) :
    LinearIndependent ℂ (fun i => ρ (auxColumn F d N i)) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro a ha
  let r (e : Primitives d N) := a (.inl e)
  let s (j : Fin (d - 1)) := -a (.inr j)
  let H := ∑ e : Primitives d N, monomial e.val (r e)
  let P := ∑ j : Fin (d - 1), monomial (residueExp j) (s j)
  have hH : H.degreeOf 1 < d := by
    refine (degreeOf_sum_le _ _ _).trans_lt ((Finset.sup_lt_iff (by omega : 0 < d)).mpr ?_)
    intro e _
    by_cases he : r e = 0
    · simp [he]; omega
    rw [degreeOf_monomial_eq _ _ he]
    exact e.property.1.2
  have hc : H.coeff 0 = 0 := by
    unfold H
    simp only [MvPolynomial.coeff_sum]
    apply Finset.sum_eq_zero
    intro e _
    rw [coeff_monomial, ite_eq_right e.property.2]
  have hp : P.totalDegree ≤ d - 2 :=
    totalDegree_finsetSum_le fun j _ =>
      (totalDegree_monomial_le _ _).trans_eq (residueExp_degree j)
  have he : F ∣ tangentNumerator F H - P := by
    unfold H P
    rw [← h.ker, map_sub,
      ← mono_sum (fun e : Primitives d N => e.val) r, ← mono_sum residueExp s]
    rw [Fintype.sum_sum_type] at ha
    simp only [map_sum, map_smul, s, neg_smul, Finset.sum_neg_distrib, map_neg,
      sub_neg_eq_add]
    exact ha
  obtain ⟨h₁, h₂⟩ := exact_low_disjoint hf hd hd' hu ρ h.bound h.ker (h.fix H hH) hc hp he
  rintro (e | j)
  · change r e = 0
    rw [← monomial_coeff Subtype.val Subtype.val_injective r e]
    exact congrArg (coeff e.val) h₁
  · apply neg_eq_zero.mp
    change s j = 0
    rw [← monomial_coeff residueExp residueExp_injective s j]
    exact congrArg (coeff (residueExp j)) h₂

end SectionConjecture.LogBound.PlaneTest
