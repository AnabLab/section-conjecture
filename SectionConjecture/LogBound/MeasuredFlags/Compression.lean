import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# One weighted sublist for a finite family of readings

Sections 16 and 19, Theorem 19.1 (`thm:pair5`). Apply
Carathéodory's theorem to all the linear measurements together,
before taking any square roots. The number of representatives is
fixed by the tests, independently of the number of lifts and
markings at a given arithmetic scale.
-/

namespace SectionConjecture.LogBound.MeasuredFlags

noncomputable section

/-- A weighted selection from the actual indices. Slots with
zero weight are permitted in order to keep the arity fixed. -/
structure WeightedSample (α : Type*) (n : ℕ) where
  index : Fin n → α
  weight : Fin n → ℝ
  nonneg : ∀ i, 0 ≤ weight i
  total : ∑ i, weight i = 1

namespace WeightedSample

variable {α D : Type*} [Fintype D] {n : ℕ}

/-- A fixed test on the weighted list. -/
def mean (p : WeightedSample α n) (f : α → ℝ) : ℝ :=
  ∑ i, p.weight i * f (p.index i)

/-- Each weight is at most one even for repeated indices. -/
theorem weight_le (p : WeightedSample α n) (i : Fin n) : p.weight i ≤ 1 :=
  (Finset.single_le_sum (f := p.weight) (fun j _ => p.nonneg j)
    (Finset.mem_univ i)).trans_eq p.total

/-- Match the entire vector with one list of representatives.
Use actual indices also in the unused positions. -/
theorem of_convexHull (x : α → D → ℝ) {m : D → ℝ}
    (hm : m ∈ convexHull ℝ (Set.range x)) :
    ∃ p : WeightedSample α (Fintype.card D + 1), ∀ j, p.mean (fun i => x i j) = m j := by
  classical
  obtain ⟨ι, fi, z, w, hr, ha, hw, ht, he⟩ := eq_pos_convex_span_of_mem_convexHull hm
  have hi : Nonempty ι := by
    by_contra! h
    simp at ht
  obtain ⟨i₀⟩ := hi
  choose r hr using fun i => hr (Set.mem_range_self i)
  have bound : Fintype.card ι ≤ Fintype.card (Fin (Fintype.card D + 1)) := by
    rw [Fintype.card_fin, ← Module.finrank_pi (ι := D) ℝ]
    exact ha.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le bound
  let W := Function.extend e w (fun _ => 0)
  let R := Function.extend e r (fun _ => r i₀)
  have hz (j) (hj : j ∉ Set.range e) : W j = 0 := Function.extend_apply' _ _ j hj
  have wn (j) : 0 ≤ W j := by
    by_cases hj : j ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hj
      rw [show W (e i) = w i from e.injective.extend_apply ..]
      exact (hw i).le
    · exact (hz j hj).ge
  have wt : ∑ j, W j = 1 :=
    (Fintype.sum_of_injective e e.injective w W hz fun i =>
      (e.injective.extend_apply ..).symm).symm.trans ht
  refine ⟨⟨R, W, wn, wt⟩, fun j => ?_⟩
  have hj := congrFun he j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hj
  refine Eq.trans (Fintype.sum_of_injective e e.injective (fun i => w i * z i j)
    (fun k => W k * x (R k) j) ?_ ?_).symm hj
  · intro k hk
    rw [hz k hk, zero_mul]
  · intro i
    simp only [W, R, e.injective.extend_apply, hr]

/-- One sublist works for every coordinate of a weighted average. -/
theorem compress [Fintype α] (x : α → D → ℝ) {w : α → ℝ}
    (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1) :
    ∃ p : WeightedSample α (Fintype.card D + 1),
      ∀ j, p.mean (fun i => x i j) = ∑ i, w i * x i j := by
  have h : ∑ i, w i • x i ∈ convexHull ℝ (Set.range x) :=
    (convex_convexHull ℝ _).sum_mem (fun i _ => hw i) ht
      fun i _ => subset_convexHull ℝ _ (Set.mem_range_self i)
  obtain ⟨p, hp⟩ := of_convexHull x h
  exact ⟨p, fun j => by simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hp j⟩

open scoped Classical

/-- Move the mass of the exceptional entries to one surviving entry
and then compress. In particular the unused slots can also be required
to pass the tests. The cost is at most the coordinate range times the
exceptional mass, with no dependence on the number of coordinates. -/
theorem good [Fintype α] (x : α → D → ℝ) {w : α → ℝ}
    (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    (G : Set α) {B : ℝ} (hd : ∀ i k j, |x i j - x k j| ≤ B)
    (hm : (∑ i, if i ∈ G then 0 else w i) < 1) :
    ∃ p : WeightedSample G (Fintype.card D + 1), ∀ j,
      |p.mean (fun i => x i.val j) - ∑ i, w i * x i j| ≤
        (∑ i, if i ∈ G then 0 else w i) * B := by
  have hn : G.Nonempty := by
    by_contra h
    have he : ∀ i, i ∉ G := fun i hi => h ⟨i, hi⟩
    simp only [he, ite_false, ht, lt_self_iff_false] at hm
  obtain ⟨i₀, hi₀⟩ := hn
  let r : α → G := fun i => if hi : i ∈ G then ⟨i, hi⟩ else ⟨i₀, hi₀⟩
  obtain ⟨v, hv⟩ := compress (fun i j => x (r i).val j) hw ht
  let p : WeightedSample G (Fintype.card D + 1) := ⟨r ∘ v.index, v.weight, v.nonneg, v.total⟩
  refine ⟨p, fun j => ?_⟩
  have he : p.mean (fun i => x i.val j) = ∑ i, w i * x (r i).val j := hv j
  rw [he, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  by_cases hi : i ∈ G
  · simp [hi, r]
  · rw [ite_eq_right hi, ← mul_sub, abs_mul, abs_of_nonneg (hw i)]
    exact mul_le_mul_of_nonneg_left (hd _ _ _) (hw i)

end WeightedSample

end
end SectionConjecture.LogBound.MeasuredFlags
