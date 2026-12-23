import SectionConjecture.LogBound.ReceiverCost.Received
import SectionConjecture.LogBound.ReceiverCost.Labels
import SectionConjecture.LogBound.Requests

/-!
# The actual common list of conditioned requests

Proposition 12.1 (`prop:two`), (12.3) and Section 23.8.
The common division and offset events are read by restriction
from any larger algebraic coefficient field.
-/

namespace SectionConjecture.LogBound.ReceiverCost

noncomputable section

open SAV IntermediateField Filter
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV Marking AffinePackets Fibres
open Counterexample.Coordinates.Prepared

attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {n : ℕ} {u : Fin n → PadicAlgCl p}
  {b : c.Prepared u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  (E : IntermediateField f.π.F ℂ_[p]) {δ : ℝ}

open MeasureTheory OAI.NumberTheory.Transcendence.PeriodBounds
open ExactCosts OAI.NumberTheory.Transcendence.Arith
open scoped OAI.NumberTheory.Transcendence.PeriodBounds.EmbeddingLaw

variable {E} {i M t : ℕ} {T : Tower} [NeZero T.n] {Z : r.Mark E i M T}
  {ρ : ℝ} {a : (r.affineGraph E i).model Z.B}
  (C : Z.Closed ρ a)
  [Algebra f.π.F C.sample.s.L] [IsScalarTower f.π.F (Stages.fixedField f E) C.sample.s.L]
  {r₀ : C.sample.R.reps → f.π.A.Point ℂ_[p]}
  (R : C.sample.Readings Z.points r₀ (r.degreeFactor E i) (r.round.k i) r.expense)
  {F : Type} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F]
  (g : C.sample.s.L →+* F) (hk : 1 < (r.round.k i : ℝ)) (d : ℕ)

/-- For each request use its offset in the marked basis, keeping
the same closed point and the same shift throughout. -/
def requests (w : Records (2 * f.π.a) T.D) (ν : Request (2 * f.π.a) d) :
    Event (sky F (some ⟨p, Fact.out⟩)) :=
  (received C R w (fun j => ν.exp j) hk).pull (sky_pull _ g)

/-- The maximum over the finite list is independent of δ, although
its upper bound can be evaluated with every admissible loss. -/
theorem requests_le (h : Adequate r E t i δ)
    {hi : (r.increase t).feasible i} (ht : T = (r.increase t).tower i hi)
    {α s : ℝ} (hα : r.window.admits α s) :
    ceiling (requests C R g hk d) ≤ RowTests.density (input C h ht hα) .common := by
  refine ceiling_le _ fun w ν => ?_
  rw [requests, Event.pull_loss]
  exact received_le C R w _ hk h ht hα

variable [MeasurableSpace (Records (2 * f.π.a) T.D)]
  {Y : Type} [MeasurableSpace Y] (τ : Measure Y) [IsProbabilityMeasure τ]
  (w : Records (2 * f.π.a) T.D)

/-- On the joint draw every requested local embedding has the
record required for (12.4). An evaluation can use `R.realizes`
at all of these embeddings at once. -/
theorem requests_inside :
    ∀ᵐ x ∂component τ (requests C R g hk d) w,
      ∀ ν : Request (2 * f.π.a) d,
        (x.2.2 ν).comp g ∈ R.event w (fun j => ν.exp j) := by
  have hp : IsProbabilityMeasure (sky F (some ⟨p, Fact.out⟩)) :=
    instIsProbabilityMeasureRingHomCompletedAtSky _
  exact component_inside τ (requests C R g hk d) w

end
end SectionConjecture.LogBound.ReceiverCost
