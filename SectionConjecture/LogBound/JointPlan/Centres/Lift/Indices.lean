import SectionConjecture.LogBound.JointPlan.Centres.Hodge

/-! # Symmetric Hodge indices of the polynomial requests -/

namespace SectionConjecture.LogBound.JointPlan.Centres

open Module
open scoped BigOperators

noncomputable section

/-- The two Hodge indices add to the total degree of the request (Lemma 14.3). -/
theorem symmetricBidegree_weight {h d : ℕ} (ν : Request h d) :
    (symmetricBidegree ν).1 + (symmetricBidegree ν).2 = ν.degree := by
  simp only [symmetricBidegree, Request.degree, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by by_cases hj : j.val < h / 2 <;> simp [hj]

private def halfIndices {h : ℕ} (e : Even h) : Fin (h / 2) ⊕ Fin (h / 2) ≃ Fin h :=
  finSumFinEquiv.trans (finCongr (by simpa only [two_mul] using Nat.two_mul_div_two_of_even e))

/-- Exchange the two halves of the absolute generator indices. -/
def swapIndices {h : ℕ} (e : Even h) : Equiv.Perm (Fin h) :=
  (halfIndices e).permCongr (Equiv.sumComm _ _)

/-- Exchanging the halves twice fixes every absolute generator index. -/
theorem swapIndices_involutive {h : ℕ} (e : Even h) :
    Function.Involutive (swapIndices e) := by
  intro i
  simp [swapIndices, Equiv.sumComm_apply]

private theorem swapIndices_lt {h : ℕ} (e : Even h) (i : Fin h) :
    (swapIndices e i).val < h / 2 ↔ ¬ i.val < h / 2 := by
  obtain ⟨j, rfl⟩ := (halfIndices e).surjective i
  have he : swapIndices e (halfIndices e j) = halfIndices e (Sum.swap j) := by
    simp [swapIndices, Equiv.sumComm_apply]
  rw [he]
  rcases j with j | j
  · have hj := j.isLt
    simp [halfIndices]
  · have hj := j.isLt
    simp [halfIndices, hj]

private def swappedRequest {h d : ℕ} (e : Even h) (ν : Request h d) : Request h d :=
  ⟨fun i => ν.exp (swapIndices e i), (Equiv.sum_comp (swapIndices e) ν.exp).le.trans ν.bound⟩

/-- Swapping the two equally sized halves of the absolute generators permutes
the requests without changing their degree bound. -/
def swapRequest {h : ℕ} (e : Even h) (d : ℕ) : Equiv.Perm (Request h d) where
  toFun := swappedRequest e
  invFun := swappedRequest e
  left_inv ν := Request.ext fun i => congrArg ν.exp (swapIndices_involutive e i)
  right_inv ν := Request.ext fun i => congrArg ν.exp (swapIndices_involutive e i)

/-- At each index, the swapped request has the exponent of the paired index. -/
@[simp] theorem swapRequest_exp {h d : ℕ} (e : Even h) (ν : Request h d) (i : Fin h) :
    (swapRequest e d ν).exp i = ν.exp (swapIndices e i) :=
  rfl

/-- The half-swap exchanges the two indices on the pure graded pieces
in Lemma 14.3 (`lem:coefs`). -/
theorem symmetricBidegree_swap {h d : ℕ} (e : Even h) (ν : Request h d) :
    symmetricBidegree (swapRequest e d ν) = (symmetricBidegree ν).swap := by
  apply Prod.ext
  · change (∑ j : Fin h, if j.val < h / 2 then ν.exp (swapIndices e j) else 0) =
      ∑ j : Fin h, if j.val < h / 2 then 0 else ν.exp j
    apply Fintype.sum_equiv (swapIndices e)
    intro j
    by_cases hj : j.val < h / 2 <;> simp [hj, swapIndices_lt]
  · change (∑ j : Fin h, if j.val < h / 2 then 0 else ν.exp (swapIndices e j)) =
      ∑ j : Fin h, if j.val < h / 2 then ν.exp j else 0
    apply Fintype.sum_equiv (swapIndices e)
    intro j
    by_cases hj : j.val < h / 2 <;> simp [hj, swapIndices_lt]

/-- Opposed bidegrees occur with equal multiplicity in the symmetric
polynomial requests of Lemma 14.3. -/
theorem symmetricBidegree_card_swap {h d : ℕ} (e : Even h) (p q : ℕ) :
    Nat.card {ν : Request h d // (symmetricBidegree ν).1 = p ∧ (symmetricBidegree ν).2 = q} =
      Nat.card {ν : Request h d // (symmetricBidegree ν).1 = q ∧ (symmetricBidegree ν).2 = p} := by
  apply Nat.card_congr
  refine (swapRequest e d).subtypeEquiv fun ν => ?_
  rw [symmetricBidegree_swap]
  exact and_comm

/-- Hodge rank data with the symmetric indices of the relative
polynomial system (Lemma 14.3). -/
def symmetricHodge {h d R : ℕ} (e : Even h) (jets : ∀ i : Fin R, Ranks.Smooth h (i.val + 1))
    (l base eqs X out : ℝ) (o : ℕ) (ho : o ≤ d) : Ranks.Hodge h d R where
  L := l
  base := base
  eqs := eqs
  X := X
  out := out
  jets := jets
  p ν := (symmetricBidegree ν).1
  q ν := (symmetricBidegree ν).2
  weight := symmetricBidegree_weight
  symmetry := symmetricBidegree_card_swap e
  omitted := o
  omitted_le := ho

/-- The rank data built from symmetric bidegrees has the prescribed
multiplicities in `HodgeData.symmetricTypes`. -/
theorem symmetricHodge_symmetricTypes {h d R : ℕ} (e : Even h)
    (jets : ∀ i : Fin R, Ranks.Smooth h (i.val + 1))
    (l base eqs X out : ℝ) (o : ℕ) (ho : o ≤ d) (p q : ℕ) :
    Nat.card {ν : Request h d // (symmetricHodge e jets l base eqs X out o ho).p ν = p ∧
      (symmetricHodge e jets l base eqs X out o ho).q ν = q} =
      Nat.card {ν : Request h d // symmetricBidegree ν = (p, q)} := by
  apply Nat.card_congr
  refine Equiv.subtypeEquivRight fun ν => ?_
  change ((symmetricBidegree ν).1 = p ∧ (symmetricBidegree ν).2 = q) ↔
    symmetricBidegree ν = (p, q)
  exact ⟨fun hν => Prod.ext hν.1 hν.2, fun hν => ⟨congrArg Prod.fst hν, congrArg Prod.snd hν⟩⟩

variable {h d : ℕ}

/-- The coefficient flag is spanned by the prescribed basis columns of
first Hodge index at least the step. -/
def coefficientFlag (b : Basis (Request h d) ℂ (Request h d → ℂ)) (p : ℤ) :
    Submodule ℂ (Request h d → ℂ) :=
  Submodule.span ℂ (b '' {ν | p ≤ ((symmetricBidegree ν).1 : ℤ)})

private def nonzeroConstantColumns (b : Basis (Request h d) ℂ (Request h d → ℂ)) :
    Finset (Request h d) := by
  classical
  exact Finset.univ.filter fun ν => constantCoefficient h d (b ν) ≠ 0

private theorem mem_nonzeroConstantColumns (b : Basis (Request h d) ℂ (Request h d → ℂ))
    (ν : Request h d) :
    ν ∈ nonzeroConstantColumns b ↔ constantCoefficient h d (b ν) ≠ 0 := by
  classical
  simp [nonzeroConstantColumns]

/-- The largest first Hodge index among columns with nonzero constant
coefficient, as in the omitted quotient of Lemma 14.3. -/
def omittedIndex (b : Basis (Request h d) ℂ (Request h d → ℂ)) : ℕ :=
  (nonzeroConstantColumns b).sup fun ν => (symmetricBidegree ν).1

/-- The index of the omitted quotient is bounded by the degree bound. -/
theorem omittedIndex_le (b : Basis (Request h d) ℂ (Request h d → ℂ)) :
    omittedIndex b ≤ d := by
  apply Finset.sup_le
  intro ν _
  have hw := symmetricBidegree_weight ν
  have hd := ν.degree_le
  omega

/-- The flag at the omitted index maps onto the constant line. -/
theorem omittedIndex_step (b : Basis (Request h d) ℂ (Request h d → ℂ))
    (hb : b (DigitBlocks.origin h d) = Pi.single (DigitBlocks.origin h d) 1) :
    (coefficientFlag b (omittedIndex b : ℤ)).map (constantCoefficient h d) = ⊤ := by
  have hs : (nonzeroConstantColumns b).Nonempty :=
    ⟨DigitBlocks.origin h d, (mem_nonzeroConstantColumns b _).mpr (by
      simp [hb, constantCoefficient])⟩
  obtain ⟨ν, hν, hp⟩ : ∃ ν ∈ nonzeroConstantColumns b, (symmetricBidegree ν).1 = omittedIndex b :=
    Finset.sup_mem_of_nonempty (f := fun ν => (symmetricBidegree ν).1) hs
  have hf : b ν ∈ coefficientFlag b (omittedIndex b : ℤ) :=
    Submodule.subset_span ⟨ν, by change (omittedIndex b : ℤ) ≤ _; rw [hp], rfl⟩
  have hc := (mem_nonzeroConstantColumns b ν).mp hν
  apply top_unique
  intro z _
  refine ⟨(z / constantCoefficient h d (b ν)) • b ν, Submodule.smul_mem _ _ hf, ?_⟩
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hc]

/-- At the next step every column has zero constant coefficient. -/
theorem omittedIndex_next (b : Basis (Request h d) ℂ (Request h d → ℂ)) :
    (coefficientFlag b ((omittedIndex b : ℤ) + 1)).map (constantCoefficient h d) = ⊥ := by
  apply bot_unique
  rw [coefficientFlag, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨ν, hν, rfl⟩, rfl⟩
  change constantCoefficient h d (b ν) = 0
  by_contra hn
  have hle : (symmetricBidegree ν).1 ≤ omittedIndex b :=
    Finset.le_sup (f := fun μ => (symmetricBidegree μ).1) ((mem_nonzeroConstantColumns b ν).mpr hn)
  change (omittedIndex b : ℤ) + 1 ≤ ((symmetricBidegree ν).1 : ℤ) at hν
  omega

/-- The constant polynomial belongs to the untwisted flag at step zero. -/
theorem constant_mem_coefficientFlag (b : Basis (Request h d) ℂ (Request h d → ℂ))
    (hb : b (DigitBlocks.origin h d) = Pi.single (DigitBlocks.origin h d) 1) :
    Pi.single (DigitBlocks.origin h d) 1 ∈ coefficientFlag b 0 := by
  rw [← hb]
  exact Submodule.subset_span ⟨_, Int.natCast_nonneg _, rfl⟩

end

end SectionConjecture.LogBound.JointPlan.Centres
