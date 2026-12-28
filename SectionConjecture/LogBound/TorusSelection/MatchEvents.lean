import SectionConjecture.LogBound.TorusLevels.WitnessPin
import SectionConjecture.LogBound.TorusSelection.GateTasks

/-!
# Retaining the receiver assignment at physical matching

The geometric certificate for an issued sequence and a family of
receiver assignments must bind the *same* frames and program orders.
The later experiment receives those assignments through the exact
family of lists, with the pointwise realization in `Certificates.realized`.
-/
set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusSelection

noncomputable section

open SAV IntermediateField Filter Topology
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV Marking AffinePackets Fibres SmallDivision
open Counterexample.Coordinates.Prepared

attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k]
  [Algebra.IsAlgebraic ℚ k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {l : o.Charts f.π.toProjector}

open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open Counterexample.Original.Charts
open AV.Local Vertical.Coefficients RowAssembly
open Counterexample Counterexample.Coordinates
open MarkedSelection TorusCharts MarkedTransfer Vertical Division

namespace Coverage

open TorusLevels OAI.NumberTheory.Transcendence.Groups
open scoped Classical

variable {e : Setup l}
variable {a : StageAt e} {u : RegisterAt a}
variable [NumberField f.π.F] [Algebra f.π.F ℂ] {z : LocalAt u}

/-- Keep the geometric certificate of the very same event witnesses. -/
def onEvents {e : Setup l}
    (valid : ∀ {a : StageAt e} {u : RegisterAt a} {z : LocalAt u}
      {q : WorkingAt z} {v : BudgetAt z} (b : SequenceAt q v), b.EventTests → Prop)
    {a : StageAt e} {u : RegisterAt a} {z : LocalAt u}
    {q : WorkingAt z} {v : BudgetAt z}
    (b : SequenceAt q v) (_ : Rule b)
    (R : b.ReceiverLists q.L z.hv e.g.place e.pair le_rfl) : Prop :=
  ∃ (T : b.EventTests) (d : b.EventChoices), valid b T ∧ d.Pinned ∧ T.Holds d ∧
    R = d.lists q.L z.hv e.g.place e.pair le_rfl

namespace Certificates

/-- Construct the one order used in the experiment from the actual
event assignments. No schedule is an input to `issue`. -/
theorem match_of_events (K : Certificates e)
    (valid : ∀ {a : StageAt e} {u : RegisterAt a} {z : LocalAt u}
      {q : WorkingAt z} {v : BudgetAt z} (b : SequenceAt q v), b.EventTests → Prop)
    (ok : ∀ {a : StageAt e} {u : RegisterAt a} {z : LocalAt u}
      {q : WorkingAt z} {v : BudgetAt z} (b : SequenceAt q v) (φ : Rule b) R,
        onEvents (e := e) valid b φ R → K.accepted b φ R)
    (issue : ∀ {a : StageAt e} {u : RegisterAt a} {z : LocalAt u}
      {q : WorkingAt z} {v : BudgetAt z} (b : SequenceAt q v),
        K.Issued b → ∃ T : b.EventTests, valid b T ∧ T.Supplied) :
    K.matchTask := by
  intro a u z q v b hb
  obtain ⟨T, ht, hT⟩ := issue b hb
  obtain ⟨d, hp, hd⟩ := GateSequence.EventTests.choose hT
  obtain ⟨φ, realize⟩ := d.matched q.L z.hv e.g.place e.pair le_rfl
  exact ⟨φ, d.lists q.L z.hv e.g.place e.pair le_rfl, realize, ok b φ _ ⟨T, d, ht, hp, hd, rfl⟩⟩

/-- Expose the geometric witness of the realizing lists for the trials.
No second family may be selected when inspecting an individual key. -/
theorem events_of_receiver (K : Certificates e)
    (valid : ∀ {a : StageAt e} {u : RegisterAt a} {z : LocalAt u}
      {q : WorkingAt z} {v : BudgetAt z} (b : SequenceAt q v), b.EventTests → Prop)
    (keep : ∀ {a : StageAt e} {u : RegisterAt a} {z : LocalAt u}
      {q : WorkingAt z} {v : BudgetAt z} (b : SequenceAt q v) (φ : Rule b) R,
        K.accepted b φ R → onEvents (e := e) valid b φ R)
    {q : WorkingAt z} {v : BudgetAt z} {b : SequenceAt q v} {φ : Rule b}
    (h : K.receiver b φ) :
    ∃ (T : b.EventTests) (d : b.EventChoices), valid b T ∧ d.Pinned ∧ T.Holds d ∧
      ∀ n i hi ha P C,
        let _ := e.g.place.valuation
        (d.lists q.L z.hv e.g.place e.pair le_rfl n i hi ha P C).Realizes
          (φ n i hi ha P C) := by
  obtain ⟨R, realize, ok⟩ := h.2
  obtain ⟨T, d, ht, hp, hd, rfl⟩ := keep b φ R ok
  exact ⟨T, d, ht, hp, hd, realize⟩

end Certificates
end Coverage
end
end SectionConjecture.LogBound.TorusSelection
