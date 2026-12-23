import SectionConjecture.LogBound.RankProfiles.Rows

/-!
# Averaging the six quantities before computing any row

Lemma 17.1. The weighted average of each jet bound equals the
bound at the weighted average of the input lengths and active
parameter. Only the normalized total weight is needed here.
-/

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence.PeriodBounds
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open Filter Topology

namespace SectionConjecture.LogBound.RankProfiles

noncomputable section

open Ranks

variable {h d R : ℕ} (H : Ranks.Hodge h d R)

/-- Evaluation of a row as an affine map, including the arc
correction for the omitted quotient. -/
def row (i : Row) : Data →ᵃ[ℝ] ℝ where
  toFun := value H i
  linear :=
    { toFun := fun x => value H i x - value H i 0
      map_add' := by
        intro x y
        have a := linear_part H i x y 1
        rw [one_smul, one_mul] at a
        rw [a]
        ring
      map_smul' := by
        intro t x
        change value H i (t • x) - value H i 0 = t * _
        have a := linear_part H i 0 x t
        rw [zero_add] at a
        rw [a, add_sub_cancel_left] }
  map_vadd' := by
    intro x y
    change value H i (y + x) = (value H i y - value H i 0) + value H i x
    have a := linear_part H i x y 1
    rw [one_smul, one_mul] at a
    rw [add_comm y, a, add_comm]

/-- The weighted sum law applies even when the active length
varies across the markings. -/
theorem average (r : Row) {n : ℕ} (w : Fin n → ℝ) (x : Fin n → Data)
    (hw : ∑ j, w j = 1) :
    ∑ j, w j * value H r (x j) = value H r (∑ j, w j • x j) := by
  change ∑ j, w j * row H r (x j) = row H r (∑ j, w j • x j)
  have e (x : Data) : row H r x = (row H r).linear x + row H r 0 :=
    congrFun (row H r).decomp x
  rw [e (∑ j, w j • x j), map_sum]
  have ej (j) : row H r (x j) = (row H r).linear (x j) + row H r 0 := e _
  simp only [ej, mul_add, Finset.sum_add_distrib, map_smul, smul_eq_mul]
  rw [← Finset.sum_mul, hw, one_mul]

/-- Every row converges when the six coordinates do, even when
the sample size is unbounded. -/
theorem limit {α : Type*} {U : Filter α} {f : α → Data} {x : Data}
    (hf : Tendsto f U (𝓝 x)) (i : Row) :
    Tendsto (fun a => value H i (f a)) U (𝓝 (value H i x)) :=
  ((row H i).continuous_of_finiteDimensional.tendsto x).comp hf

end
end SectionConjecture.LogBound.RankProfiles
