import SectionConjecture.LogBound.Flags.Receiver
import SectionConjecture.LogBound.PhaseTests.Control
import SectionConjecture.LogBound.PhaseTests.Rotation

/-!
# From the complex estimates to the phase input of a replica

In §23.8 the private translation and the starting point precede all
geometric decisions. The tests may be specified separately for each
successful replica after fixing the cloud ultrafilter. Only the tests
at that replica need simultaneous control.
-/

open Filter Topology MeasureTheory UnitAddTorus

namespace SectionConjecture.LogBound.Flags.PhaseTests

noncomputable section

/-- The geometric list of §23.8. Alternative markings on the
receiver side are not another index in this list. -/
structure Batch (d : ℕ) where
  size : ℕ
  n : Fin size → ℕ
  windows : ∀ j, Windows d (n j)
  budget : ∀ j, (windows j).Budget
  allowance : Fin size → ℝ
  positive : ∀ j, 0 < allowance j
  small : ∑ j, ((budget j).total / allowance j) ^ 2 < 1 / 2

variable {d : ℕ} {v : UnitAddTorus (Fin d)} (hv : Averages v)
  (w : UnitAddTorus (Fin d)) (B : Batch d)

/-- One phase passes every complex approximation in this list. -/
def Batch.Good (B : Batch d) (u : UnitAddTorus (Fin d)) : Prop :=
  ∀ j, rms ((B.windows j).error u) < B.allowance j

/-- The costs of Lemma 23.2 on the orbit fixed by the arithmetic
experiment, before applying the joint Markov estimate. -/
def errors (hv : Averages v) : Errors where
  n := B.size
  cost j i := (B.windows j).cost (B.allowance j) (w + i • v)
  nonneg _ _ := Windows.cost_nonneg _ _ _
  mean j := ∫ u, (B.windows j).cost (B.allowance j) u ∂law d
  average j := hv w _ ((B.windows j).continuous_cost _)
  small := lt_of_le_of_lt (Finset.sum_le_sum fun j _ => (B.budget j).integral _) B.small

theorem good (i : ℕ) (h : ∀ j, (errors w B hv).cost j i < 1) :
    B.Good (w + i • v) := fun j => Windows.of_cost_lt (B.positive j) _ (h j)

/-- Theorem 19.1 (`thm:pair5`), §23.8. Choose the rotation first.
After the cloud, the geometric list and row comparisons may depend on
the successful replica. There is one orbit index for the entire list,
and the unit choices still have to work on every requested receiver. -/
theorem prepare (d : ℕ) :
    ∃ v : UnitAddTorus (Fin d), MeasurePreserving (fun w => w + v) (law d) (law d) ∧
      ∀ (w : UnitAddTorus (Fin d)) (B : Batch d) {h r : ℕ}
        (a : Targets h r) (σ : ℝ) (U : Ultrafilter ℕ) (ok : ℕ → ℕ → Prop)
        (units : Units h r U ok),
        (∀ i : ℕ, B.Good (w + i • v) → ∀ u : ∀ b ν, units.tuples b ν,
          (∀ᶠ b in U, ok b i ∧ ∀ ν, units.valid i b ν (u b ν)) →
          Nonempty (Observations a σ)) →
        Nonempty (ReplicaTests a σ U ok) := by
  obtain ⟨v, hm, hv⟩ := rotation d
  refine ⟨v, hm, ?_⟩
  intro w B h r a σ U ok units observe
  exact ⟨⟨errors w B hv, units, fun i hi => observe i (good hv w B i hi)⟩⟩

end

end SectionConjecture.LogBound.Flags.PhaseTests
