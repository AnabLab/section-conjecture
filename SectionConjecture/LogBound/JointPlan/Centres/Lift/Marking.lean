import SectionConjecture.LogBound.JointPlan.Centres.Lift.Filtration
import SectionConjecture.LogBound.JointPlan.Centres.Lift.Polynomial
import SectionConjecture.LogBound.JointPlan.Centres.Effects
import SectionConjecture.LogBound.JointPlan.Centres.Outputs

/-!
# Conjugation of the marked monomials and evaluation at the arc centre

The marking of Lemma 14.3 need only exchange the absolute generators
modulo constants under conjugation. The product estimate transports
this relation to every weight. The constant terms themselves decide
which Hodge step is omitted.
-/

namespace SectionConjecture.LogBound.JointPlan.Centres

open Module MvPolynomial
open scoped BigOperators ComplexConjugate

noncomputable section

private theorem totalDegree_prod_difference_le {J σ : Type} (s : Finset J)
    (f g : J → MvPolynomial σ ℂ)
    (hf : ∀ j, (f j).totalDegree ≤ 1) (hg : ∀ j, (g j).totalDegree ≤ 1)
    (hfg : ∀ j, (f j - g j).totalDegree ≤ 0) :
    ((∏ j ∈ s, f j) - ∏ j ∈ s, g j).totalDegree ≤ s.card - 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi,
      Nat.add_sub_cancel]
    by_cases hs : s.Nonempty
    · let F := ∏ j ∈ s, f j
      let G := ∏ j ∈ s, g j
      change (f i * F - g i * G).totalDegree ≤ s.card
      have hG : G.totalDegree ≤ s.card := by
        refine (totalDegree_finsetProd _ _).trans ?_
        simpa using Finset.sum_le_sum (fun j (_ : j ∈ s) => hg j)
      have h₁ : ((f i - g i) * G).totalDegree ≤ s.card := by
        have := hfg i
        exact (totalDegree_mul _ _).trans (by omega)
      have h₂ : (f i * (F - G)).totalDegree ≤ s.card := by
        have hFG : (F - G).totalDegree ≤ s.card - 1 := ih
        have := hs.card_pos
        have := hf i
        exact (totalDegree_mul _ _).trans (by omega)
      calc
        (f i * F - g i * G).totalDegree =
            ((f i - g i) * G + f i * (F - G)).totalDegree := by
          congr 1
          ring
        _ ≤ _ := (totalDegree_add _ _).trans (max_le h₁ h₂)
    · have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      simpa only [he, Finset.prod_empty, mul_one, Finset.card_empty] using hfg i

/-- Linear forms that differ by constants give the same leading terms in a monomial
of positive degree. This gives conjugation modulo lower weights for the marked
forms in trperiod.tex, Lemma 14.3. -/
theorem monomial_difference_lt {h d : ℕ} (f g : Fin h → MvPolynomial (Fin h) ℂ)
    (hf : ∀ j, (f j).totalDegree ≤ 1) (hg : ∀ j, (g j).totalDegree ≤ 1)
    (hfg : ∀ j, (f j - g j).totalDegree ≤ 0)
    (ν : Request h d) (hν : 0 < ν.degree) :
    ((∏ j, f j ^ ν.exp j) - ∏ j, g j ^ ν.exp j).totalDegree < ν.degree := by
  let J := Σ j : Fin h, Fin (ν.exp j)
  have hc : Fintype.card J = ν.degree := by simp [J, Request.degree]
  have hprod (u : Fin h → MvPolynomial (Fin h) ℂ) :
      (∏ j : J, u j.1) = ∏ j, u j ^ ν.exp j := by
    change (∏ j : Σ i : Fin h, Fin (ν.exp i), u j.1) = _
    simp only [Fintype.prod_sigma, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hdeg := totalDegree_prod_difference_le (Finset.univ : Finset J)
    (fun j => f j.1) (fun j => g j.1) (fun j => hf j.1) (fun j => hg j.1)
    (fun j => hfg j.1)
  rw [hprod f, hprod g, Finset.card_univ, hc] at hdeg
  omega

/-- On the weight-graded piece, conjugation of the marked monomials exchanges the
two halves of the linear forms (trperiod.tex, Lemma 14.3). The error has strictly
lower total degree. -/
theorem marked_monomial_difference_lt {h d : ℕ} (e : Even h)
    (u : MvPolynomial (Fin h) ℂ ≃ₐ[ℂ] MvPolynomial (Fin h) ℂ)
    (hu : ∀ i, (u (MvPolynomial.X i)).totalDegree ≤ 1)
    (hc : ∀ i, (MvPolynomial.map (starRingEnd ℂ) (u (MvPolynomial.X i)) -
      u (MvPolynomial.X (swapIndices e i))).totalDegree ≤ 0)
    (ν : Request h d) (hν : 0 < ν.degree) :
    (MvPolynomial.map (starRingEnd ℂ) (u (MvPolynomial.monomial
      (Finsupp.equivFunOnFinite.symm ν.exp) 1)) - u (MvPolynomial.monomial
      (Finsupp.equivFunOnFinite.symm (swapRequest e d ν).exp) 1)).totalDegree < ν.degree := by
  have hmon (μ : Request h d) :
      monomial (Finsupp.equivFunOnFinite.symm μ.exp) (1 : ℂ) =
        ∏ j, (X j : MvPolynomial (Fin h) ℂ) ^ μ.exp j := by
    rw [monomial_eq, map_one, one_mul]
    exact Finsupp.prod_fintype _ _ (fun j => pow_zero (X j))
  have hswap : (∏ j, u (X (swapIndices e j)) ^ ν.exp j) =
      ∏ j, u (X j) ^ (swapRequest e d ν).exp j := by
    refine Fintype.prod_equiv (swapIndices e) _ _ fun j => ?_
    rw [swapRequest_exp, swapIndices_involutive e j]
  simp only [hmon, map_prod, map_pow]
  rw [← hswap]
  exact monomial_difference_lt (fun i => map (starRingEnd ℂ) (u (X i)))
    (fun i => u (X (swapIndices e i)))
    (fun i => (totalDegree_le_of_support_subset (support_map_subset _ _)).trans (hu i))
    (fun i => hu (swapIndices e i)) hc ν hν

variable {h d : ℕ}

private theorem polynomial_star (v : Request h d → ℂ) :
    polynomial (star v) = MvPolynomial.map (starRingEnd ℂ) (polynomial v) := by
  simp only [polynomial, map_sum, MvPolynomial.map_monomial]
  rfl

/-- An affine period marking. On the weight-one quotient complex conjugation
interchanges the two lists of absolute generators. The constants encode the
choice of lift of these generators in relative cohomology. -/
structure PeriodMarking (e : Even h) where
  coord : MvPolynomial (Fin h) ℂ ≃ₐ[ℂ] MvPolynomial (Fin h) ℂ
  degree (j : Fin h) : (coord (X j)).totalDegree ≤ 1
  conjugate (j : Fin h) : (MvPolynomial.map (starRingEnd ℂ) (coord (X j)) -
    coord (X (swapIndices e j))).totalDegree ≤ 0

namespace PeriodMarking

variable {e : Even h} (a : PeriodMarking e)

private theorem unit (d : ℕ) :
    periodBasis d a.coord a.degree (DigitBlocks.origin h d) =
      Pi.single (DigitBlocks.origin h d) 1 := by
  have he : Finsupp.equivFunOnFinite.symm (DigitBlocks.origin h d).exp =
      (0 : Fin h →₀ ℕ) := Finsupp.equivFunOnFinite_symm_coe (0 : Fin h →₀ ℕ)
  funext ν
  rw [← coeff_polynomial (periodBasis d a.coord a.degree (DigitBlocks.origin h d)) ν,
    ← coeff_polynomial (Pi.single (DigitBlocks.origin h d) 1) ν,
    polynomial_periodBasis, polynomial_origin, he, ← C_apply, map_one, map_one]

/-- Passing to the relative symmetric power in Lemma 14.3. Degree-one
conjugation modulo constants implies conjugation modulo lower weight in
every degree, without changing the marking on the coefficient space. -/
def coefficients (d : ℕ) : CoefficientBasis e d where
  basis := periodBasis d a.coord a.degree
  unit := a.unit d
  filtered := span_periodBasis_weight d a.coord a.degree
  conjugate ν := by
    by_cases hn : 0 < ν.degree
    · rw [span_periodBasis_weight, mem_weight_iff_totalDegree _ (by omega),
        polynomial_sub, polynomial_star, polynomial_periodBasis, polynomial_periodBasis]
      have ht := marked_monomial_difference_lt e a.coord a.degree a.conjugate ν hn
      omega
    · have h0 : ν = DigitBlocks.origin h d := by
        apply Request.ext
        intro j
        have hj : ν.exp j ≤ ν.degree :=
          Finset.single_le_sum (f := ν.exp) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
        change ν.exp j = 0
        omega
      subst ν
      have ht : swapRequest e d (DigitBlocks.origin h d) = DigitBlocks.origin h d := by
        apply Request.ext
        intro j
        rw [swapRequest_exp]
        rfl
      rw [ht, a.unit]
      have hs : star (Pi.single (DigitBlocks.origin h d) 1 : Request h d → ℂ) =
          Pi.single (DigitBlocks.origin h d) 1 := by
        funext μ
        by_cases hμ : μ = DigitBlocks.origin h d
        · subst μ
          simp
        · simp [Pi.single_eq_of_ne hμ]
      rw [hs, sub_self]
      exact Submodule.zero_mem _

variable (d : ℕ)

private theorem constantCoefficient_basis (ν : Request h d) :
    constantCoefficient h d ((a.coefficients d).basis ν) =
      ∏ j, constantCoeff (a.coord (X j)) ^ ν.exp j := by
  have hm : monomial (Finsupp.equivFunOnFinite.symm ν.exp) (1 : ℂ) =
      ∏ j, (X j : MvPolynomial (Fin h) ℂ) ^ ν.exp j := by
    rw [monomial_eq, map_one, one_mul]
    exact Finsupp.prod_fintype _ _ (fun j => pow_zero (X j))
  rw [← polynomial_constantCoeff]
  change constantCoeff (polynomial (periodBasis d a.coord a.degree ν)) = _
  rw [polynomial_periodBasis, hm]
  simp only [map_prod, map_pow]

/-- If a marked generator of type `(1,0)` has nonzero constant coefficient, its
degree-`d` power detects the last possible omitted Hodge index in Lemma 14.3
(`trperiod.tex`). -/
theorem omittedIndex_eq_degree_of_nonzero_constant
    (hc : ∃ i : Fin h, i.val < h / 2 ∧ constantCoeff (a.coord (X i)) ≠ 0) :
    omittedIndex (a.coefficients d).basis = d := by
  classical
  obtain ⟨i, hi, hci⟩ := hc
  let ν : Request h d := ⟨Pi.single i d, by simp⟩
  have hν : (symmetricBidegree ν).1 = d := by
    change (∑ j : Fin h, if j.val < h / 2 then Pi.single i d j else 0) = d
    rw [Finset.sum_eq_single i]
    · simp [hi]
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  have hv : constantCoefficient h d ((a.coefficients d).basis ν) ≠ 0 := by
    rw [constantCoefficient_basis]
    change (∏ j : Fin h, constantCoeff (a.coord (X j)) ^ Pi.single i d j) ≠ 0
    rw [Finset.prod_eq_single i]
    · simpa only [Pi.single_eq_same] using pow_ne_zero d hci
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  apply le_antisymm (omittedIndex_le _)
  by_contra! hlt
  have hm : (a.coefficients d).basis ν ∈ coefficientFlag (a.coefficients d).basis
      ((omittedIndex (a.coefficients d).basis : ℤ) + 1) :=
    Submodule.subset_span ⟨ν, by
      change (omittedIndex (a.coefficients d).basis : ℤ) + 1 ≤ _
      rw [hν]
      omega, rfl⟩
  have himg : constantCoefficient h d ((a.coefficients d).basis ν) ∈
      (coefficientFlag (a.coefficients d).basis
        ((omittedIndex (a.coefficients d).basis : ℤ) + 1)).map (constantCoefficient h d) :=
    ⟨_, hm, rfl⟩
  rw [omittedIndex_next, Submodule.mem_bot] at himg
  exact hv himg

/-- If the marked generators of type `(1,0)` have zero constant coefficient,
only Hodge index zero survives evaluation at the origin in Lemma 14.3
(`trperiod.tex`). -/
theorem omittedIndex_eq_zero_of_zero_constant
    (hc : ∀ i : Fin h, i.val < h / 2 → constantCoeff (a.coord (X i)) = 0) :
    omittedIndex (a.coefficients d).basis = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro hi
  have hmap : (coefficientFlag (a.coefficients d).basis
      (omittedIndex (a.coefficients d).basis : ℤ)).map (constantCoefficient h d) = ⊥ := by
    apply bot_unique
    rw [coefficientFlag, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨ν, hν, rfl⟩, rfl⟩
    change (omittedIndex (a.coefficients d).basis : ℤ) ≤ ((symmetricBidegree ν).1 : ℤ) at hν
    have hp : (symmetricBidegree ν).1 ≠ 0 := by omega
    change (∑ j : Fin h, if j.val < h / 2 then ν.exp j else 0) ≠ 0 at hp
    obtain ⟨j, hj, hj'⟩ : ∃ j : Fin h, j.val < h / 2 ∧ ν.exp j ≠ 0 := by
      by_contra! hn
      exact hp (Finset.sum_eq_zero fun j _ => by by_cases hj : j.val < h / 2 <;> simp [hj, hn])
    change constantCoefficient h d ((a.coefficients d).basis ν) ∈ (⊥ : Submodule ℂ ℂ)
    rw [Submodule.mem_bot, constantCoefficient_basis]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hc j hj, zero_pow hj'])
  exact top_ne_bot ((omittedIndex_step _ (a.coefficients d).unit).symm.trans hmap)

end PeriodMarking

end

end SectionConjecture.LogBound.JointPlan.Centres
