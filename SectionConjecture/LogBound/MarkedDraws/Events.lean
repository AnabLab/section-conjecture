import SectionConjecture.LogBound.MarkedDraws.Orders
import SectionConjecture.LogBound.RowLaws.Parameters

/-!
# All the actual offset events at the retained level

Proposition 12.1 (`prop:two`) and equations (12.3)–(12.4).
Pass from the finite marked field to the algebraic closure. Keep
the shift, selected point and prescribed local roots fixed.
-/

namespace SectionConjecture.LogBound.MarkedDraws

noncomputable section

open SAV IntermediateField Filter Topology
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV Marking AffinePackets Fibres SmallDivision
open Counterexample.Coordinates.Prepared

attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {B : Disk l.T ℂ_[p]} {W : Set (D.S → ℂ_[p])}
  {t i : ℕ} {q : ℕ} (P : Packet r E D B W t i q)

open MeasureTheory OAI.NumberTheory.Transcendence
open PeriodBounds PeriodBounds.ExactCosts VolumeComparison Arith ReceiverCost
open scoped EmbeddingLaw
attribute [local instance] Packet.ground Packet.tower


/-- The alternatives at the precise order chosen at this stage. -/
abbrev Packet.Label := Records (2 * f.π.a) P.point.T.D

/-- The positive reduced order makes every label set finite. -/
theorem Packet.positive : NeZero P.point.T.D := ⟨P.point.T.long.ne'⟩

attribute [local instance] Packet.positive

variable (d : ℕ)

/-- The actual event on the algebraic closure for each
receiver, with the common shift and the two small roots. -/
def Packet.events (w : P.Label) (ν : Request (2 * f.π.a) d) :
    Event (sky qbar (JointSampling.prime p)) :=
  requests P.point.C P.readings (subq P.point.C.sample.s.L) P.size d w ν

variable {δ : ℝ} (h : Adequate r E t i δ)
  {α s' : ℝ} (ha : r.window.admits α s')

/-- Row input at the prescribed band and loss. Both the
height and reduced order refer to the same point. -/
def Packet.input : RowCost.Input r.window.toBand (r.round.k i) δ :=
  ReceiverCost.input P.point.C h (MarkedDraws.tower P.point) ha

/-- The common receiver ceiling itself uses no loss exponent.
It satisfies the bound at every admissible one. -/
theorem Packet.ceiling_le : ceiling (P.events d) ≤
    RowTests.density (P.input h ha) .common :=
  requests_le P.point.C P.readings (subq P.point.C.sample.s.L)
    P.size d h (MarkedDraws.tower P.point) ha

/-- All offsets on the original draw have their correct
record above the marked sample. -/
theorem Packet.inside {Y : Type} [MeasurableSpace Y] (τ : Measure Y)
    [IsProbabilityMeasure τ] (w : P.Label) :
    ∀ᵐ x ∂component τ (P.events d) w, ∀ ν : Request (2 * f.π.a) d,
      (x.2.2 ν).comp (subq P.point.C.sample.s.L) ∈
        P.readings.event w (fun j => ν.exp j) :=
  requests_inside P.point.C P.readings (subq P.point.C.sample.s.L) P.size d τ w

end
end SectionConjecture.LogBound.MarkedDraws
