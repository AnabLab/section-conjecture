import SectionConjecture.LogBound.ProductDisks.Book
import SectionConjecture.LogBound.OperandTests.Phase
import SectionConjecture.LogBound.JointPlan.Retained

/-!
# The prepared registers of one successful replica

Section 23.8, Theorem 19.1 (`thm:pair5`) and (21.1), with
erratum A-3. Keep the same root cover, ordered addresses and
measurements for the actual outcome on each retained list.
-/

namespace SectionConjecture.LogBound.JointInputs

noncomputable section

open Filter Topology Flags Volume Sampling Construction Planning JointPlan RowLaws
open Hubs UnitGrid Realization
open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

variable {B : Model} {h d q N m : ℕ} {v : RowLaws.Batch B h N q}
  {r : Reports v} {sel : ℕ → ℕ}
  {u : (v.stage.T.retain sel).experiment.Outcome} {σ k : ℝ} {z : Regime}
  {p : ℕ} [Fact p.Prime] {D : Lifts h d} {i : ℕ} {place : Reverse.Place p}

/-- Data before the private rotation is selected. Readings are
required only at rotations meeting the strict window tests. -/
structure Replica (place : Reverse.Place p) (r : Reports v) (sel : ℕ → ℕ)
    (u : (v.stage.T.retain sel).experiment.Outcome) (m : ℕ)
    (D : Lifts h d) (i : ℕ) (σ : ℝ) (z : Regime) (k : ℝ) where
  book : ProductDisks.Book z k v.stage.B.d
  receivers : Lists p h d u.cloud (u.ok m)
  display : ∀ j, (∀ a, Flags.rms ((book.group a).read (angle v.stage.setup sel u j))
      < book.allowance a) →
    ∃ t : OperandTests.Addresses r sel u m j d σ, t.Displays place D i book.list receivers

namespace Replica

variable (a : Replica place r sel u m D i σ z k)

/-- Make the pair comparison from the addresses for the actual
two orders. The rotation does not affect the choice of receivers. -/
def observations : AtReplica place r.book sel u m D i σ :=
  OperandTests.replica place r sel u m D i σ a.book.list a.receivers
    (fun j hj => a.display j ((a.book.good _).mp hj))

/-- The preparation uses exactly the charts in the test. -/
theorem prepared {j : a.observations.C.Label} (h : a.book.Fits j) :
    PreparedAt a.observations.C z k j :=
  a.book.prepared h

end Replica

end
end SectionConjecture.LogBound.JointInputs
