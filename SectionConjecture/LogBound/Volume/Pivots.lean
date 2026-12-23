import SectionConjecture.LogBound.Volume.Operands

/-!
# From the two pivot volumes to a scored mean

Lemma 22.2 (`lem:pivot`), (22.2) (`eq:tworows`), §23.7.
The input identity is at the raw threshold R q, before taking
the mean over windows. The restoring factor is the same for all
windows and for the same test at the two places.
-/

open OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice
open MeasureTheory Set Filter Topology

namespace SectionConjecture.LogBound.Volume

noncomputable section

open Flags

variable {n : ℕ} {q w : ℝ}

attribute [local instance] Operands.lattice Operands.book Operands.metric Operands.priced

/-- Normalized mean of raw volumes, in signal units. -/
def score (R : ℝ) (v : Fin n → ℝ) : ℝ := ∑ i, (n : ℝ)⁻¹ * (v i / R)

/-- Two lists of raw normalized log volumes after the cloud limit. -/
structure Terms (n : ℕ) where
  plus : Fin n → ℝ
  minus : Fin n → ℝ

namespace Terms

variable {a : Operands n} {u : Terms n}

/-- Equation (22.2) at one mesh point. The pivot correction has
cancelled, with the column scores restored on the same columns. -/
def Pivots (u : Terms n) (a : Operands n) (w q : ℝ) : Prop :=
  ∀ i, vol (a.x i ⊔ shift (a.y i) (-(a.R * q))) - vol (a.x i) =
    w * (u.plus i - u.minus i)

/-- The coefficient q₀ P₀ multiplies the difference of two means. -/
theorem Pivots.formula (h : u.Pivots a w q) :
    a.increment.F q = w * (score a.R u.plus - score a.R u.minus) := by
  rw [a.formula, score, score, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [h i]
  ring

/-- The two lists can have different lattices and different
scales. Only the factor from (22.2) has to be shared. -/
def pair (u v : Terms n) (a b : Operands n) (hw : 0 ≤ w) : Scores where
  weight := w
  nonneg := hw
  pPlus := score a.R u.plus
  pMinus := score a.R u.minus
  cPlus := score b.R v.plus
  cMinus := score b.R v.minus

end Terms

end
end SectionConjecture.LogBound.Volume
