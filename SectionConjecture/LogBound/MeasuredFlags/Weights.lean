import SectionConjecture.LogBound.MeasuredFlags.Compression
import SectionConjecture.LogBound.Active.Evaluation

/-!
# Weighted stage means

Sections 15–16 and Theorem 19.1 (`thm:pair5`). The probability
vector varies with the ordinary index. Its componentwise stage
readings again sum to one. The same stage weights apply to all
tests in a fixed finite sample.
-/

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence.PeriodBounds
open Nonstandard Grid Transport Availability
open Filter Topology

namespace SectionConjecture.LogBound.MeasuredFlags

noncomputable section

open Active Active.Stage

namespace WeightedSample

variable {Γ : ℕ → Type*} {n c : ℕ} {u v : ℕ → ℕ}
variable (p : ∀ i, WeightedSample (Γ i) n)
variable {U : Ultrafilter (Stage u v c)} (hU : Tendsto Stage.world U.toFilter World.good)

/-- Read each weight before taking the outer limit. -/
def stageWeight (q : Stage u v c) (j : Fin n) : ℝ :=
  q.read fun i => (p i).weight j

include hU in
theorem evaluates_weight (j : Fin n) :
    Evaluates U (fun i => (p i).weight j) (fun q => stageWeight p q j) :=
  (Evaluates.unit hU (f := fun i => (p i).weight j)
    fun i => ⟨(p i).nonneg j, (p i).weight_le j⟩).1

include hU in
/-- The stage weights are a probability vector on a large set of stages. -/
theorem stage_probability :
    ∀ᶠ q in U.toFilter, (∀ j, 0 ≤ stageWeight p q j) ∧ ∑ j, stageWeight p q j = 1 := by
  have hn : ∀ᶠ q in U.toFilter, ∀ j, 0 ≤ stageWeight p q j := by
    rw [eventually_all]
    intro j
    exact (Evaluates.unit hU (f := fun i => (p i).weight j)
      fun i => ⟨(p i).nonneg j, (p i).weight_le j⟩).2.mono fun _ h => h.1
  have ht := Evaluates.sum hU Finset.univ (fun j _ => evaluates_weight p hU j)
  simp only [WeightedSample.total] at ht
  filter_upwards [hn, ht, Evaluates.one hU] with q h a b
  exact ⟨h, a.2.symm.trans b.2⟩

include hU in
/-- Evaluate all summands, including the weights, at the same stage. -/
theorem evaluates_mean {X : ∀ i, Γ i → ℝ} {z : Fin n → Stage u v c → ℝ}
    (hz : ∀ j, Evaluates U (fun i => X i ((p i).index j)) (z j)) :
    Evaluates U (fun i => (p i).mean (X i)) (fun q => ∑ j, stageWeight p q j * z j q) :=
  Evaluates.sum hU Finset.univ (fun j _ => Evaluates.mul hU (evaluates_weight p hU j) (hz j))

end WeightedSample

end
end SectionConjecture.LogBound.MeasuredFlags
