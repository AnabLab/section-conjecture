import SectionConjecture.LogBound.MeasuredFlags.Means
import SectionConjecture.LogBound.Shear.Product

/-!
# Product registers with one weight per selected slot

Lemma 17.1 (`lem:table`) and Theorem 19.1 (`thm:pair5`).
Supply the same standard parts of the weights to both registers.
Define the family on every stage, including exceptional stages on
which the standard parts are not a probability vector.
-/

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence.PeriodBounds
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open Filter Topology

namespace SectionConjecture.LogBound.MeasuredFlags

noncomputable section

open Active Active.Stage

namespace WeightedSample

variable {Γ : ℕ → Type*} {n c : ℕ} {u v : ℕ → ℕ}
variable (p : ∀ i, WeightedSample (Γ i) n) {U : Ultrafilter (Stage u v c)}

open scoped Classical

/-- Stage weights with a probability vector also outside the good stages. -/
def weights (q : Stage u v c) : Fin n → ℝ :=
  if (∀ j, 0 ≤ stageWeight p q j) ∧ ∑ j, stageWeight p q j = 1 then
    stageWeight p q
  else (p 0).weight

theorem weights_nonneg (q : Stage u v c) (j : Fin n) : 0 ≤ weights p q j := by
  unfold weights
  split
  · rename_i h
    exact h.1 j
  · exact (p 0).nonneg j

theorem weights_total (q : Stage u v c) : ∑ j, weights p q j = 1 := by
  unfold weights
  split
  · rename_i h
    exact h.2
  · exact (p 0).total

theorem weights_agree (hU : Tendsto Stage.world U.toFilter World.good) :
    weights p =ᶠ[U.toFilter] stageWeight p :=
  (stage_probability p hU).mono fun _ h => ite_eq_left h

variable {A B : ℕ → Type} [∀ j, AddCommGroup (A j)] [∀ j, AddCommGroup (B j)]
variable [∀ j, Alphabet (A j)] [∀ j, Alphabet (B j)]

/-- A fixed arity for both registers, independent of the number
of markings at the scale selected by the stage. -/
def product (x : ℕ → ∀ q : Stage u v c, Shear.Two (M := q.world) A B u q.i) :
    Shear.Product A B u v c where
  points := x
  n _ := n
  weight := weights p
  nonneg := weights_nonneg p
  total := weights_total p

end WeightedSample

end
end SectionConjecture.LogBound.MeasuredFlags
