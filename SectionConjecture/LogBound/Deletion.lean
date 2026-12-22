import SectionConjecture.LogBound.Requests

/-!
# Supermodular restriction lengths

In §17 the same complex measurements must work for all requests. The proofs below
use one length function on the lattice of restrictions. They apply to any finite
average with common weights. No direct-sum decomposition of the receiving
p-adic point is required.
-/

namespace SectionConjecture.LogBound

/-- Supermodularity, with the sign appropriate to lengths of restrictions. -/
structure Length {α : Type*} [Lattice α] (m : α → ℝ) : Prop where
  mono : Monotone m
  supermod : ∀ x y, m x + m y ≤ m (x ⊓ y) + m (x ⊔ y)

namespace Length

variable {α : Type*} [Lattice α] {m : α → ℝ}

/-- Finite means may be taken on the common side *before* combining the losses.
This needs nonnegative weights, but not normalization. -/
theorem weighted {ι : Type*} [Fintype ι] {f : ι → α → ℝ}
    (hf : ∀ i, Length (f i)) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) :
    Length (fun x => ∑ i, w i * f i x) := by
  constructor
  · intro x y hxy
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ((hf i).mono hxy) (hw i)
  · intro x y
    simp only [← Finset.sum_add_distrib, ← mul_add]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left ((hf i).supermod x y) (hw i)

/-- Lemma 17.2 (`lem:const`), the extra constant line. Only an upper
bound for the intersection and a lower bound for the sum of the two
constant inputs are needed. -/
theorem extra_constant (hm : Length m) {PI pcC pc U : α} {l : ℝ}
    (hinter : PI ⊓ pcC ≤ pc) (hsum : PI ⊔ pcC ≤ U)
    (hpc : m pc + l ≤ m pcC) : m PI + l ≤ m U := by
  linarith only [hm.supermod PI pcC, hm.mono hinter, hm.mono hsum, hpc]

variable [OrderTop α]

/-- The loss at an intersection is bounded by the sum of individual losses.
The use of `u ⊓ ...` makes the empty case valid for any ambient subgroup. -/
theorem meet_loss (hm : Length m) {ι : Type*} (u : α) (D : ι → α)
    (hD : ∀ i, D i ≤ u) (s : Finset ι) :
    m u - m (u ⊓ s.inf D) ≤ ∑ i ∈ s, (m u - m (D i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.inf_insert, Finset.sum_insert ha, inf_left_comm]
    have hle : D a ⊔ (u ⊓ s.inf D) ≤ u := sup_le (hD a) inf_le_left
    linarith only [hm.supermod (D a) (u ⊓ s.inf D), hm.mono hle, ih]

/-- The telescoping step of Theorem 17.4 (`thm:short`). The hypothesis
`hcut` expresses equality of limiting lengths. It does not demand literal
equality of finite subgroups at adjacent digit cuts. -/
theorem telescope (hm : Length m) {ι : Type*} [Fintype ι] {s : ℕ}
    (U : ℕ → α) (D : ℕ → ι → α)
    (hD : ∀ j < s, ∀ i, D j i ≤ U j)
    (hcut : ∀ j < s, m (U j ⊓ Finset.univ.inf (D j)) ≤ m (U (j+1))) :
    m (U 0) - m (U s) ≤ ∑ i, ∑ j ∈ Finset.range s, (m (U j) - m (D j i)) := by
  rw [Finset.sum_comm, ← Finset.sum_range_sub' (fun j => m (U j)) s]
  refine Finset.sum_le_sum fun j hj => ?_
  have hjs := Finset.mem_range.mp hj
  exact (sub_le_sub_left (hcut j hjs) _).trans (hm.meet_loss (U j) (D j) (hD j hjs) _)

end Length
end SectionConjecture.LogBound
