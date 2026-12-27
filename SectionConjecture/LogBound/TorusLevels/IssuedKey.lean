import SectionConjecture.LogBound.TorusLevels.WindowBank
import SectionConjecture.LogBound.OperandCosts.ProgramPairs

/-!
# Placing the H programs at the calendar length

Trchoice 407–425 and trmean 190–222. Form the two expansions on the
full list of marked sheets, carrying the proof of its length with them.
A single transport places both banks and their preparations at the
prescribed length. The other four instructions are independent.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.OperandSheets.HSlots

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux FullRows
open PadicSchanuel.LocalWeights Schanuel Schanuel.Presentation Schanuel.Pairing
open OperandLetters Schanuel.ThermalPrice PlacementMean InternalSheets PriceRows CostedLists
open MarkedCatalogue SignedSamples
open scoped Classical

/-- One key with a common allocation, frame and window projection for
all labels. The bank still has its native number of rows. -/
structure IssuedKey (D : Design) (l o n d : ℕ) (Λ Label : Type) [Fintype Λ]
    (m₀ : ℕ) (K α charge : ℝ) where
  h : ℕ
  w : ℕ
  len : l = h
  alloc : Allocation o d Λ m₀ K α charge
  bank : WindowBank D w
  win : Fin h → Fin w
  data : Label → LabelData alloc bank win n

namespace IssuedKey

variable {D : Design} {l o n d : ℕ} {Λ Label : Type} [Fintype Λ]
    {m₀ : ℕ} {K α charge : ℝ} (q : IssuedKey D l o n d Λ Label m₀ K α charge)

/-- The program placed into the five instructions. -/
def program (a : Label) : HProgram D l o n d := q.len.symm ▸ (q.data a).program

private theorem cast_back {l h : ℕ} (e : l = h) (x : HProgram D h o n d) :
    (e ▸ (e.symm ▸ x : HProgram D l o n d) : HProgram D h o n d) = x := by
  cases e
  rfl

/-- Recover the original label data when applying the trace estimate. -/
def uniform : UniformKey q.alloc q.win
    (fun a : Label => (q.len ▸ q.program a : HProgram D q.h o n d)) :=
  ⟨q.bank, q.data, fun a => cast_back q.len (q.data a).program⟩

private def uncast {h : ℕ} {A : Allocation o d Λ m₀ K α charge}
    (e : l = h) {x : HProgram D h o n d} (t : Expansions A x) :
    Expansions A (e.symm ▸ x : HProgram D l o n d) := by
  cases e
  exact t

/-- The expansion input of the issued design, at the calendar length. -/
def expansion (a : Label) : Expansions q.alloc (q.program a) :=
  let t := q.data a
  uncast q.len (x := t.program) ⟨t.s', t.leaf', t.last, t.s, t.leaf, rfl⟩

end IssuedKey

variable {D : Design} {l h o n d : ℕ} [NeZero n] [NeZero d]
  {k M : ℝ} {b j : ℕ} {hk : 2 ≤ k} {E : Envelope}

/-- The price data needed by the issuing construction, before the
rounding margin. The common point gates keep their own payment. -/
def Paid (x : HProgram D h o n d) (hk : 2 ≤ k) (b j : ℕ) (M : ℝ) (E : Envelope) : Prop :=
  x.lead.Fits hk b j M E ∧ x.internal.Fits hk b j M E ∧
    ∀ i c, x.common.s.Carries
      ((x.common.leaf i c).leaf.point x.common.js x.common.jc n d x.common.ι x.common.hζ)

private theorem paid_cast (e : l = h) (x : HProgram D h o n d) (hx : Paid x hk b j M E) :
    Paid (e.symm ▸ x : HProgram D l o n d) hk b j M E := by
  cases e
  exact hx

theorem IssuedKey.paid {Λ Label : Type} [Fintype Λ] {m₀ : ℕ} {K α charge : ℝ}
    (q : IssuedKey D l o n d Λ Label m₀ K α charge) (a : Label)
    (h : Paid (q.data a).program hk b j M E) : Paid (q.program a) hk b j M E :=
  paid_cast q.len _ h

end SectionConjecture.LogBound.OperandSheets.HSlots

namespace SectionConjecture.LogBound.TorusLevels

open SAV Filter Topology OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Vertical Division Complexity Equations JetHeight
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection.Geometry
attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k]
  [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {B : Disk l.T ℂ_[p]} {W : Set (D.S → ℂ_[p])} {t i : ℕ}

open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open MarkedDraws
attribute [local instance] Packet.ground Packet.tower

open MarkedCentres PriceRows Scales TorusCharts
attribute [local instance] Minors.field Minors.number Minors.finite
open MeasureTheory VolumeComparison ReceiverCost
open scoped EmbeddingLaw
open Marking Vertical AGp.Mark JointPlan PeriodBoxes Sampling
attribute [local instance] Packet.positive probability

variable [Algebra f.π.F ℂ]
attribute [local instance] Model.space Model.prob Model.aux Model.markov
open RowLaws PadicSchanuel.LocalWeights VolumeComparison.PriceSelection
attribute [local instance] Observation.space JointPlan.Source.finite
open RowAssembly PriceBounds CostedLists MarkedSelection
open RowExtension ThermalSamples MarkedCatalogue CatalogueLevels
variable {d : ℕ} {Y : Roof qbar Set.univ}
open RowAssembly.Lists
namespace PricePlan

variable {U : Opens D} {w : Working U} (g : PricePlan r E B t w)
  (P : Packet r E D B U.W t i w.w.q)

open Construction ProgramModes

variable (hi : g.threshold ≤ i) {z : Regime}
  (V : Calendars r.window.toBand g.depth (r.round.k i) z)
  (T : OperandLetters.Instructions (2 * f.π.a) d g.Active)

open SignedSamples OperandSheets OperandCosts
attribute [local instance] GateBlock.fintype GateBlock.field GateBlock.number

namespace ProgramPlacements

variable {g P hi V T} {ns ds : ℕ} [NeZero ns] [NeZero ds]
  {Λ : Type} [Fintype Λ] {m₀ : ℕ} {charge : ℝ}

variable
  (key : ∀ n j, (g.issuedCounts P hi V T).start j ≤ n →
    ∀ (ν : Request (2 * f.π.a) d) (y : g.Active),
    HSlots.IssuedKey (T.design n j ν y .H) ((g.issuedCounts P hi V T).len n j ν y)
      ((g.params i P).ordinary + (g.params i P).privateDim) ns ds Λ P.Label m₀
      (r.round.k i) y.1.val.val.1 charge)
  (other : ∀ n j, (g.issuedCounts P hi V T).start j ≤ n →
    ∀ ν y t, t ≠ LogBound.Test.H → P.Label →
      Banks (T.design n j ν y t) ((g.issuedCounts P hi V T).len n j ν y)
        ((g.params i P).ordinary + (g.params i P).privateDim))

/-- The main bank of H is the lead expansion from the key itself. -/
def ofKeys : g.ProgramPlacements P hi V T ns ds where
  main n j hn ν y t a := if ht : t = .H then
      ht.symm ▸ ((key n j hn ν y).program a).lead
    else other n j hn ν y t ht a
  program n j hn ν y := (key n j hn ν y).program
  lead _ _ _ _ _ _ := rfl

open scoped Classical in
/-- Apply the price check to all five tests at the unrounded cutoff. -/
theorem priced_of_keys {η : ℝ} (hη : 0 < η) (room : g.ScoreRoom T η)
    (ordinary : ∀ n j hn ν y t ht a,
      (other n j hn ν y t ht a).Fits (P.two w.w) n j g.cutoff g.env)
    (paid : ∀ n j hn ν y a, HSlots.Paid ((key n j hn ν y).data a).program
      (P.two w.w) n j g.cutoff g.env) :
    (ofKeys key other).Priced where
  room n j _ := Placements.room_at_cutoff hη room n j
  main n j hn ν y t a := by
    by_cases ht : t = .H
    · subst t
      exact ((key n j hn ν y).paid a (paid n j hn ν y a)).1
    · simp only [ofKeys, dite_eq_right ht]
      exact ordinary n j hn ν y t ht a
  depth n j hn ν y a := ((key n j hn ν y).paid a (paid n j hn ν y a)).2.1.depth
  pit n j hn ν y a := ((key n j hn ν y).paid a (paid n j hn ν y a)).2.1.pit
  motion n j hn ν y a := ((key n j hn ν y).paid a (paid n j hn ν y a)).2.2

end ProgramPlacements
end PricePlan
end SectionConjecture.LogBound.TorusLevels
end
