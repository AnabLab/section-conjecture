import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Combinatorics.Matroid.Rank.ENat

/-!
# Bases adapted to a filtration

Step 5 of the proof of the product theorem used in §8 of *The Abelian Zilber–Pink Conjecture*
(24 September 2026, `08-cut.tex`, `eq:cut-product-threshold`). This is the combinatorial part.

The variables of the blocks are given weights that decrease quickly from one block to the next.
In a matroid on the variables choose a basis greedily from the first block on, and another one
greedily from the last block on. If the ratio of the products of their weights is small, the rank
is additive at each cut between blocks (`exists_bases`).
-/

open Finset

namespace SectionConjecture.Phase2.ProductTheorem

variable {ι : Type*}

/-- A basis adapted to an increasing sequence of subsets. -/
theorem exists_isBasis_inter (M : Matroid ι) (hE : M.E = Set.univ) {S : ℕ → Set ι}
    (hS : Monotone S) (n : ℕ) :
    ∃ I ⊆ S n, ∀ j ≤ n, M.IsBasis (I ∩ S j) (S j) := by
  induction n with
  | zero =>
    obtain ⟨I, hI⟩ := M.exists_isBasis (S 0) (hE ▸ Set.subset_univ _)
    refine ⟨I, hI.subset, fun j hj => ?_⟩
    obtain rfl : j = 0 := by omega
    rwa [Set.inter_eq_left.mpr hI.subset]
  | succ n ih =>
    obtain ⟨I, hI, h⟩ := ih
    have hIn := h n le_rfl
    rw [Set.inter_eq_left.mpr hI] at hIn
    obtain ⟨J, hJ, hIJ⟩ := hIn.indep.subset_isBasis_of_subset (hI.trans (hS n.le_succ))
      (hE ▸ Set.subset_univ _)
    refine ⟨J, hJ.subset, fun j hj => ?_⟩
    rcases Nat.lt_or_ge n j with hj' | hj'
    · obtain rfl : j = n + 1 := by omega
      rwa [Set.inter_eq_left.mpr hJ.subset]
    · have hJn : I = J ∩ S n := hIn.eq_of_subset_indep (hJ.indep.subset Set.inter_subset_left)
        (Set.subset_inter hIJ hI) Set.inter_subset_right
      have : J ∩ S j = I ∩ S j := by
        rw [hJn, Set.inter_assoc, Set.inter_eq_right.mpr (hS hj')]
      rw [this]
      exact h j hj'

/-- An independent subset is no larger than a basis. -/
theorem card_le_of_isBasis [Finite ι] {M : Matroid ι} {I J : Finset ι} {S : Set ι}
    (hI : M.IsBasis I S) (hJ : M.Indep J) (hJS : (J : Set ι) ⊆ S) : J.card ≤ I.card := by
  have h1 := hJ.encard_le_eRk_of_subset hJS
  rw [← hI.encard_eq_eRk, Set.encard_coe_eq_coe_finsetCard, Set.encard_coe_eq_coe_finsetCard] at h1
  exact_mod_cast h1

/-- An independent subset of the size of a basis is a basis. -/
theorem isBasis_of_card_le [Finite ι] {M : Matroid ι} (hE : M.E = Set.univ) {I J : Finset ι}
    {S : Set ι} (hI : M.IsBasis I S) (hJ : M.Indep J) (hJS : (J : Set ι) ⊆ S)
    (h : I.card ≤ J.card) : M.IsBasis J S := by
  obtain ⟨K, hK, hJK⟩ := hJ.subset_isBasis_of_subset hJS (hE ▸ Set.subset_univ _)
  lift K to Finset ι using Set.toFinite K
  have h1 := card_le_of_isBasis hI hK.indep hK.subset
  have h2 : J = K := Finset.eq_of_subset_of_card_le (by exact_mod_cast hJK) (h1.trans h)
  rwa [h2]

/-- Abel summation: if the levels `L` drop by at least `a` from each block to the next, and `B`
has at least as many elements as `B'` in each initial union of blocks, and more in one of them,
then the total level of `B` exceeds that of `B'` by at least `a`. -/
theorem sum_level_add_le [Fintype ι] {r : ℕ} (l : ι → ℕ) (hl : ∀ i, l i < r) (L : ℕ → ℝ)
    (hL : L r = 0) {a : ℝ} (ha : 0 ≤ a) (hgap : ∀ j, j + 1 < r → a ≤ L j - L (j + 1))
    {B B' : Finset ι} (hcard : B'.card = B.card)
    (hle : ∀ j, (B'.filter (l · ≤ j)).card ≤ (B.filter (l · ≤ j)).card)
    (hlt : ∃ j, (B'.filter (l · ≤ j)).card < (B.filter (l · ≤ j)).card) :
    ∑ i ∈ B', L (l i) + a ≤ ∑ i ∈ B, L (l i) := by
  have key (C : Finset ι) : ∑ i ∈ C, L (l i) =
      ∑ j ∈ range r, ((C.filter (l · ≤ j)).card : ℝ) * (L j - L (j + 1)) := by
    have h1 (i : ι) : L (l i) = ∑ j ∈ range r, if l i ≤ j then L j - L (j + 1) else 0 := by
      rw [← Finset.sum_filter]
      have : (range r).filter (l i ≤ ·) = Finset.Ico (l i) r := by
        ext j
        simp [and_comm]
      rw [this, Finset.sum_Ico_eq_sum_range]
      have := Finset.sum_range_sub' (fun n => L (l i + n)) (r - l i)
      rw [Nat.add_sub_cancel' (hl i).le, hL, sub_zero, add_zero] at this
      exact this.symm
    rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  obtain ⟨j₀, hj₀⟩ := hlt
  have hfull (C : Finset ι) {j : ℕ} (hj : r ≤ j + 1) : C.filter (l · ≤ j) = C :=
    Finset.filter_true_of_mem fun i _ => by have := hl i; omega
  have hj₀r : j₀ + 1 < r := by
    by_contra h
    rw [hfull _ (not_lt.mp h), hfull _ (not_lt.mp h)] at hj₀
    omega
  rw [key, key, ← sub_nonneg, add_comm, ← sub_sub, ← sub_right_comm, ← Finset.sum_sub_distrib,
    sub_nonneg]
  have hterm (j : ℕ) (hj : j ∈ range r) :
      0 ≤ ((B.filter (l · ≤ j)).card : ℝ) * (L j - L (j + 1)) -
        ((B'.filter (l · ≤ j)).card : ℝ) * (L j - L (j + 1)) := by
    rw [← sub_mul]
    by_cases hjr : j + 1 < r
    · exact mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (hle j))) (ha.trans (hgap j hjr))
    · rw [hfull _ (not_lt.mp hjr), hfull _ (not_lt.mp hjr), hcard, sub_self, zero_mul]
  refine le_trans ?_ (Finset.single_le_sum hterm (Finset.mem_range.mpr
    (show j₀ < r by omega)))
  rw [← sub_mul]
  have h1 : (1 : ℝ) ≤ (B.filter (l · ≤ j₀)).card - (B'.filter (l · ≤ j₀)).card := by
    rw [le_sub_iff_add_le']
    exact_mod_cast hj₀
  calc a ≤ L j₀ - L (j₀ + 1) := hgap j₀ hj₀r
    _ ≤ _ := le_mul_of_one_le_left (ha.trans (hgap j₀ hj₀r)) h1

/-- The multiplicative form of `sum_level_add_le`. -/
theorem mul_prod_le [Fintype ι] {r : ℕ} (l : ι → Fin r) (D : Fin r → ℕ) (hD : ∀ j, 0 < D j)
    {A : ℕ} (hA : 0 < A) (hsep : ∀ j i, j < i → A * D i ≤ D j) {B B' : Finset ι}
    (hcard : B'.card = B.card)
    (hle : ∀ j : ℕ, (B'.filter fun i => (l i : ℕ) ≤ j).card ≤
      (B.filter fun i => (l i : ℕ) ≤ j).card)
    (hlt : ∃ j : ℕ, (B'.filter fun i => (l i : ℕ) ≤ j).card <
      (B.filter fun i => (l i : ℕ) ≤ j).card) :
    A * ∏ i ∈ B', D (l i) ≤ ∏ i ∈ B, D (l i) := by
  let L : ℕ → ℝ := fun j => if h : j < r then Real.log (D ⟨j, h⟩) else 0
  have hLl (i : ι) : L (l i) = Real.log (D (l i)) := by simp [L]
  have hDr (j) : (0 : ℝ) < D j := Nat.cast_pos.mpr (hD j)
  have hAr : (0 : ℝ) < A := Nat.cast_pos.mpr hA
  have h := sum_level_add_le (fun i => (l i : ℕ)) (fun i => (l i).2) L (by simp [L])
    (Real.log_nonneg (Nat.one_le_cast.mpr hA)) (fun j hj => by
      have hj' : j < r := by omega
      simp only [L, hj, hj', dite_eq_left]
      rw [le_sub_iff_add_le, ← Real.log_mul hAr.ne' (hDr _).ne']
      refine Real.log_le_log (mul_pos hAr (hDr _)) ?_
      exact_mod_cast hsep ⟨j, hj'⟩ ⟨j + 1, hj⟩ (by simp [Fin.lt_def])) hcard hle hlt
  simp only [hLl] at h
  rw [← Real.log_prod fun i _ => (hDr _).ne', ← Real.log_prod fun i _ => (hDr _).ne', add_comm,
    ← Real.log_mul hAr.ne' (Finset.prod_pos fun i _ => hDr _).ne'] at h
  have := (Real.log_le_log_iff (mul_pos hAr (Finset.prod_pos fun i _ => hDr _))
    (Finset.prod_pos fun i _ => hDr _)).mp h
  exact_mod_cast this

/-- Either two bases have products of weights whose ratio is at least `A`, or one basis is
compatible with each cut between the blocks. -/
theorem exists_bases [Fintype ι] (M : Matroid ι) (hE : M.E = Set.univ) {r : ℕ} (l : ι → Fin r)
    (D : Fin r → ℕ) (hD : ∀ j, 0 < D j) {A : ℕ} (hA : 0 < A)
    (hsep : ∀ j i, j < i → A * D i ≤ D j) :
    (∃ B B' : Finset ι, M.IsBase B ∧ M.IsBase B' ∧ B'.card = B.card ∧
      A * ∏ i ∈ B', D (l i) ≤ ∏ i ∈ B, D (l i)) ∨
    ∃ B : Finset ι, M.IsBase B ∧ ∀ j : ℕ,
      M.IsBasis (B ∩ {i | (l i : ℕ) < j}) {i | (l i : ℕ) < j} ∧
      M.IsBasis (B ∩ {i | (l i : ℕ) < j}ᶜ) {i | (l i : ℕ) < j}ᶜ := by
  classical
  let S : ℕ → Set ι := fun j => {i | (l i : ℕ) < j}
  let S' : ℕ → Set ι := fun j => {i | r ≤ (l i : ℕ) + j}
  have hS : Monotone S := fun i j hij a ha => lt_of_lt_of_le ha hij
  have hS' : Monotone S' := fun i j hij a (ha : r ≤ _) => show r ≤ _ by omega
  have hSr : S r = Set.univ := Set.eq_univ_of_forall fun i => (l i).2
  have hSr' : S' r = Set.univ := Set.eq_univ_of_forall fun i => show r ≤ _ by omega
  obtain ⟨B, -, hB⟩ := exists_isBasis_inter M hE hS r
  obtain ⟨B', -, hB'⟩ := exists_isBasis_inter M hE hS' r
  lift B to Finset ι using Set.toFinite B
  lift B' to Finset ι using Set.toFinite B'
  have hBb : M.IsBase B := by
    have := hB r le_rfl
    rw [hSr, Set.inter_univ, ← hE] at this
    exact Matroid.isBasis_ground_iff.mp this
  have hBb' : M.IsBase B' := by
    have := hB' r le_rfl
    rw [hSr', Set.inter_univ, ← hE] at this
    exact Matroid.isBasis_ground_iff.mp this
  have hcard : B'.card = B.card := by
    have h1 := hE ▸ hBb.isBasis_ground
    have h2 := hE ▸ hBb'.isBasis_ground
    exact le_antisymm (card_le_of_isBasis h1 hBb'.indep (Set.subset_univ _))
      (card_le_of_isBasis h2 hBb.indep (Set.subset_univ _))
  have hcoe (C : Finset ι) (j : ℕ) :
      ((C.filter fun i => (l i : ℕ) < j : Finset ι) : Set ι) = (C : Set ι) ∩ S j := by
    ext i; simp [S]
  have hBj (j : ℕ) : M.IsBasis (B ∩ S j) (S j) := by
    rcases le_total j r with hj | hj
    · exact hB j hj
    · have : S j = S r := (hSr ▸ Set.eq_univ_of_univ_subset (hSr ▸ hS hj))
      rw [this]
      exact hB r le_rfl
  have hle (j : ℕ) : (B'.filter fun i => (l i : ℕ) < j).card ≤
      (B.filter fun i => (l i : ℕ) < j).card := by
    refine card_le_of_isBasis (S := S j) ?_ (hBb'.indep.subset ?_) ?_
    · rw [hcoe]
      exact hBj j
    · exact_mod_cast Finset.filter_subset _ _
    · rw [hcoe]
      exact Set.inter_subset_right
  by_cases hlt : ∃ j : ℕ, (B'.filter fun i => (l i : ℕ) ≤ j).card <
      (B.filter fun i => (l i : ℕ) ≤ j).card
  · refine Or.inl ⟨B, B', hBb, hBb', hcard, ?_⟩
    refine mul_prod_le l D hD hA hsep hcard (fun j => ?_) hlt
    simpa only [Nat.lt_succ_iff] using hle (j + 1)
  · refine Or.inr ⟨B, hBb, fun j => ⟨hBj j, ?_⟩⟩
    push Not at hlt
    have heq : (B'.filter fun i => (l i : ℕ) < j).card =
        (B.filter fun i => (l i : ℕ) < j).card := by
      refine le_antisymm (hle j) ?_
      cases j with
      | zero => simp
      | succ j => simpa only [Nat.lt_succ_iff] using hlt j
    have hcoe' (C : Finset ι) :
        ((C.filter fun i => ¬ (l i : ℕ) < j : Finset ι) : Set ι) = (C : Set ι) ∩ (S j)ᶜ := by
      ext i; simp [S]
    have hB'c : M.IsBasis (B' ∩ (S j)ᶜ) (S j)ᶜ := by
      rcases le_total j r with hj | hj
      · have : (S j)ᶜ = S' (r - j) := by
          ext i
          simp only [S, S', Set.mem_compl_iff, Set.mem_ofPred_eq]
          omega
        rw [this]
        exact hB' _ (Nat.sub_le _ _)
      · have : (S j)ᶜ = ∅ := by
          rw [Set.compl_empty_iff]
          exact Set.eq_univ_of_univ_subset (hSr ▸ hS hj)
        rw [this, Set.inter_empty]
        exact M.empty_indep.isBasis_self
    change M.IsBasis (B ∩ (S j)ᶜ) (S j)ᶜ
    rw [← hcoe'] at hB'c ⊢
    refine isBasis_of_card_le hE hB'c (hBb.indep.subset ?_) ?_ ?_
    · exact_mod_cast Finset.filter_subset _ _
    · rw [hcoe']
      exact Set.inter_subset_right
    · have h1 := Finset.card_filter_add_card_filter_not (s := B) fun i => (l i : ℕ) < j
      have h2 := Finset.card_filter_add_card_filter_not (s := B') fun i => (l i : ℕ) < j
      omega

end SectionConjecture.Phase2.ProductTheorem
