import SectionConjecture.LogBound.JointPlan.Centres.Frame
import SectionConjecture.LogBound.Realization.Replication

/-!
# The repetitions of the lifts of a frame

Theorem 19.1 (`thm:pair5`) and §23.8, with the averages of trlist.tex 45–63 (blueprint
`Proof-PrescribedRows.md` §8.1). `RecoveredTables.measured` reads the lifts of a frame through
two repetitions of length `g.arc.n`: `b₀` for the four common tests and `b₁` for `H`. Each comes
from one list, enumerated by its markings and its `P` windows. An entry reads the lift of its
marking: a common lift for `b₀`; for `b₁` the lift of an arc marking, which is a lift of the frame
through the fixed bijection between the arc and the common lifts. The frame has no field saying
that its law is uniform or that every lift carries the same number of markings, so both are
hypotheses of `Frame.repetition`.
-/

namespace SectionConjecture.LogBound.JointPlan

noncomputable section

open Realization
open scoped Classical

attribute [local instance] Frame.finite

variable {S : MarkedWires.Shape} {h d : ℕ}

namespace Frame

variable (f : Frame S h d) (w : ℕ → ℕ) (width ε : ℝ) (t : ℕ)

/-- **The markings of a list repeat the law of the frame** (trlist.tex 45–63; blueprint
`Proof-PrescribedRows.md` §8.1). The entry `b` of the list is the window `(o b).2` of the marking
`(o b).1`, and it reads the lift of that marking. The law of the frame is uniform at `i` and every
lift carries `c` markings. At `N = g.arc.n`, which is positive by `g.arc.pos`, the common markings
give `b₀` and the arc markings give `b₁` in `RecoveredTables.measured`. -/
def repetition {i N M P c : ℕ} (hN : 0 < N) (o : Fin N ≃ Fin M × Fin P) (lift : Fin M → f.Γ i)
    (hu : ∀ a, f.law.weight i a = (Fintype.card (f.Γ i) : ℝ)⁻¹)
    (hc : ∀ a, (Finset.univ.filter (lift · = a)).card = c) :
    (f.lifts w width ε t).Repetition i N :=
  Lifts.Repetition.ofMarkings hN o lift hu hc

/-- The entry `b` reads the lift of its marking. -/
@[simp]
theorem repetition_index {i N M P c : ℕ} (hN : 0 < N) (o : Fin N ≃ Fin M × Fin P)
    (lift : Fin M → f.Γ i) (hu : ∀ a, f.law.weight i a = (Fintype.card (f.Γ i) : ℝ)⁻¹)
    (hc : ∀ a, (Finset.univ.filter (lift · = a)).card = c) (b : Fin N) :
    (f.repetition w width ε t hN o lift hu hc).index b = lift (o b).1 :=
  rfl

end Frame

end
end SectionConjecture.LogBound.JointPlan
