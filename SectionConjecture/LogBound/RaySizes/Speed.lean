import SectionConjecture.LogBound.RaySizes.Log

/-!
# The squared speed depends only on the chain

Equation (15.1) and the reference lines of [S, lines 5019–5042].
Sum the successive differences of squares over the groups recorded
at the taps. This allows the two places to use different simultaneous
charts for the same flag.
-/

namespace SectionConjecture.LogBound.RaySizes

noncomputable section
open Flags
open scoped Classical

variable {A : Type} [AddCommGroup A] {n cap : ℕ} {D : Chain A}
    {c : Chart A n} {p q : Profile}

/-- The telescoping expression in the orders of the subgroups.
The initial group has level zero. -/
def energy (D : Chain A) (cap : ℕ) : ℝ :=
  ∑ l ∈ Finset.range cap, (2 * (l : ℝ) + 1) * Real.log (Nat.card (D (l+1)) : ℝ)

/-- Accumulate the row contribution up to its last active position. -/
theorem telescope (x : ℝ) {b : ℕ} (hb : b ≤ cap) :
    ∑ l ∈ Finset.range cap, (2 * (l : ℝ) + 1) * (if l + 1 ≤ b then x else 0) =
      x * (b : ℝ) ^ 2 := by
  rw [← Finset.sum_subset (Finset.range_mono hb) (by
    intro l _ hl
    rw [ite_eq_right (show ¬l+1 ≤ b from by simp at hl; omega), mul_zero])]
  refine Finset.sum_range_induction _ (fun j => x * (j : ℝ) ^ 2) (by simp) b ?_
  intro l hl
  rw [ite_eq_left (show l + 1 ≤ b from hl)]
  push_cast
  ring

/-- At each slot in either row use its original alphabet. All slot
dimensions are accounted for by the chain of subgroup sizes. -/
theorem energy_eq [Finite A] (h : c.Reads D p) (hf : p.Fits n cap) :
    energy D cap =
    ∑ j ∈ Finset.range n,
      (weight (c.u j) * (p.u j : ℝ) ^ 2 + weight (c.v j) * (p.v j : ℝ) ^ 2) := by
  unfold energy
  simp_rw [level h, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  obtain ⟨hu, hv⟩ := hf j (Finset.mem_range.mp hj)
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib, telescope _ hu, telescope _ hv]

end
end SectionConjecture.LogBound.RaySizes
