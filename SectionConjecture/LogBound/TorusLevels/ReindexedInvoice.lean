import SectionConjecture.LogBound.TorusLevels.Invoice
import SectionConjecture.LogBound.TorusLevels.LastInvoice

/-!
# Reindex the two lists before the terminal action

Trchoice 34–107 and 371–425. Both inverse orders are fixed when
verifying the geometric estimates. The terminal prices are taken from
the very same two lists in their original belt coordinates.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusLevels

noncomputable section

open SAV Filter Topology OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Vertical Division Complexity Equations JetHeight
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection.Geometry
attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
  [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {σ ρ : Type} {u : σ → l.T.R} {z : ρ → l.T.R} {T : Tower l.sectionAtZero u}
  {α : Rate T.forms} {K : IntermediateField ℚ k} {e : ℕ}
  {A : MarkedJets.Preparation T z} {H : D.ListOnOpen z A.rate A.field A.exponent}
  {B : Disk l.T ℂ_[p]} {W : Set (D.S → ℂ_[p])} {t i : ℕ}
  {q : ℕ}

open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open MarkedDraws
attribute [local instance] Packet.ground Packet.tower

open MarkedCentres PriceRows Scales TorusCharts
attribute [local instance] Minors.field Minors.number Minors.finite

variable {τ : Type} {V : TorusCharts.Values l.T τ} {F : V.Presentation u}
  {L : RationalRows.ListBound H (F.slots ρ f.π.a)} {hv : V.Fits B}
  [Finite σ] [Finite ρ] [Finite τ]
attribute [local instance] TorusSamples.finite
open MeasureTheory VolumeComparison ReceiverCost
open scoped EmbeddingLaw
open Marking Vertical AGp.Mark JointPlan PeriodBoxes Sampling
attribute [local instance] Packet.positive probability

variable [NumberField f.π.F] [Algebra f.π.F ℂ]
attribute [local instance] Model.space Model.prob Model.aux Model.markov
open RowLaws PadicSchanuel.LocalWeights VolumeComparison.PriceSelection
attribute [local instance] Observation.space JointPlan.Source.finite
open RowAssembly PriceBounds CostedLists MarkedSelection
open RowExtension ThermalSamples MarkedCatalogue CatalogueLevels
attribute [local instance] actualHDaysLaws

variable {d : ℕ} {Y : Roof qbar Set.univ}

open MarkedAgreement MarkedTransfer MarkedLimits
open RowAssembly.Lists

variable {place : Reverse.Place p} {pair : Pair p Y}
  {he : A.rate.exponent + A.exponent ≤ C₁}

open Construction ProductDisks PassiveWindows
open OAI.AlgebraicGeometry.ZilberPink.Nonstandard

attribute [local instance] actualHDaysDigit
attribute [local instance] actualHDaysArena

variable {O : ℕ → Opens D} {w : ∀ j, Working (O j)}

open JointInputs Flags Realization RetainedTests CalibratedSides ChosenModes

open PhysicalLayer
attribute [local instance] JointPlan.Frame.finite JointPlan.Frame.metric

namespace PreparedPlan

open OperandLetters OperandSheets PricePlan JointPlan.Centres OperandCosts
open PriceChange.RoleSlots

variable {U : Opens D} {w₁ : Working U} {z₀ : Regime} (a : PreparedPlan r E B t w₁ z₀)

variable {a} {U₁ : Type} [CommRing U₁] [IsDomain U₁] {lifts : ℕ+}
  {hi : a.plan.threshold ≤ i} {P : Packet r E D B U.W t i w₁.w.q}

namespace DirectCommon

open OAI.Analysis.Harmonic OAI.NumberTheory.Transcendence
open PeriodBounds VolumeComparison Puiseux Groups
open Schanuel Presentation Circuit CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost Flags HodgeBounds.DiagramBounds BoundaryCosts HodgeBounds
open FinitePanels Schanuel.Pairing FullRows LeafLinks LeafPlacement LeafTemplates
open BoundaryCosts.Physical LeafGates ArchOutput
open scoped Alphabet Classical OAI.Analysis.Harmonic

attribute [local instance] actualHDaysSky
attribute [local instance] WindowErrors.Arch.nonzero
open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open ShearCalibration AnnularComparison
open Schanuel.ThermalPrice PriceChange PriceBounds
open scoped Grid

open SeedEstimates SeedEstimates.ArchSlice
open OperandSheets CostedLists PriceRows MarkedCatalogue
open OperandLetters PlacementMean RowLaws InternalSheets TraceCharts
open MovingGates SignedSamples Pivot

variable {Δ : Type} [Fintype Δ] {r₀ : ℕ} {charge : ℝ}

namespace IssuedBelts

variable {T₀ : Prescriptions (2 * f.π.a) d a.plan.Active} {η₀ : ℝ} {n j : ℕ}
    {ν : Request (2 * f.π.a) d} {y₀ : a.plan.Active}
    (b : IssuedBelts a hi P T₀ η₀ Δ r₀ charge n j ν y₀)

open OperandCosts Scales Arith PriceChange.TerminalBudget

variable (hn : rawStart a hi P T₀ j ≤ n) (ℓ : P.Label) (g U₁ U₂ U₃ : ℝ)

local notation "A" => b.lead ℓ
local notation "Z" => b.inside ℓ
local notation "scale₁" => r.round.k i
local notation "H" => ordinary r.window.toBand scale₁ + ramp r.window.toBand scale₁


open TorusSelection.Coverage.HReading
open PadicSchanuel.Polylogarithm Real

open PriceChange TourFormats.ScalarBills

set_option genInjectivity false in
set_option genSizeOfSpec false in
/-- Geometric hypotheses on the original pair at this label. The actual
rates and height parameters belong to the packet. Only the visible
entries on each of the two lists need the substitution bounds. -/
structure ListEstimates (scale : ℕ) (t : LabelTerms) (mesh : RoleSlots.Depths)
    (slots : ℕ) (pool : Pool)
    (onArc onCommon : HodgeBounds.CompositeHeights.Airy qbar → Prop)
    (rates : PacketRates) (heightA heightB room : ℝ) where
  same : rates = t.tariff.table.rates
  hk : 1 ≤ (scale : ℝ)
  dep : mesh = RoleSlots.Depths.atPitch t.tariff.cusp t.tariff.delta t.tariff.time
    scale mesh.a t.tariff.hc t.tariff.hd t.tariff.ht (zero_lt_one.trans_le hk)
  card : (slots : ℝ) ≤ room
  depth : ℕ
  charged : pool.Charged depth (1 + log scale) t.tariff.pool
  arcHeight : 1 + log scale ≤ heightA
  commonHeightBound : 1 + log scale ≤ heightB
  geom : 0 ≤ t.tariff.geom
  inverse : 0 ≤ t.tariff.inverse
  invCost : Emb.Budget t.inv.val t.tariff.inverse
  amount : t.tariff.lifts → ℝ
  positive : ∀ z, 0 ≤ amount z
  total : ∀ z, amount z + t.tariff.pool +
    (Radial.archRate t.tariff.prime t.tariff.coeff t.tariff.L + 4) + t.tariff.geom + 4 ≤
      t.tariff.amount z
  /-- Reserve the full origin term once for the time direction of
  the regular terminal budget. The common bound stays at every lift. -/
  origin : ∃ z : t.tariff.lifts, t.tariff.inverse + (t.tariff.pool : ℝ) +
    (Radial.archRate t.tariff.prime t.tariff.coeff t.tariff.L + 4) + t.tariff.geom + 4 ≤
      t.tariff.amount z
  moved : t.tariff.lifts → HodgeBounds.CompositeHeights.Airy qbar
  movedCost : ∀ z, Emb.Budget (moved z).val (amount z * (1 + log scale) * heightB)
  arcAxes : ∀ wa, t.tariff.ArcBound scale pool t.inv wa →
    onArc wa
  commonAxes : ∀ wb, t.tariff.InsideBound scale pool moved wb →
    onCommon wb

/-- Both local ranges are unchanged by the inverse ordering of a receipt.
This includes an empty day because the two orders are equivalent. -/
private theorem listed_ranges {B₀ : Type} [Fintype B₀] {ι₀ : B₀ → Type} [∀ z, Finite (ι₀ z)]
    {k₀ J₀ α₀ η₀ : ℝ} {v₀ : Moving ι₀ k₀ J₀ α₀} {I₀ D₀ : Type}
    (x : I₀ → HRead v₀) (s : SeedEstimates.Program k₀ η₀ J₀ α₀) (e₀ : I₀ ≃ D₀) :
    Set.range (BeltRows.pointFares x) =
      Set.range (BeltRows.pointFares (fun h => x (e₀.symm h))) ∧
    Set.range (BeltRows.seedFares s I₀) = Set.range (BeltRows.seedFares s D₀) := by
  refine ⟨BeltRows.original_range _ _ e₀ e₀.surjective ?_,
    BeltRows.original_range _ _ e₀ e₀.surjective (fun _ => rfl)⟩
  exact fun h => congrArg (BeltRows.pointFares x) (e₀.symm_apply_apply h).symm

/-- Pull back the estimate using the exact order, including repeated entries. -/
private theorem all_rows {I D : Type} (e : I ≃ D) (Q : I → Prop)
    (h : ∀ j, Q (e.symm j)) (i : I) : Q i :=
  Eq.mp (congrArg Q (e.symm_apply_apply i)) (h (e i))


variable (terms : LabelTerms) {mkA mkC : ℕ} (ea : (b.lead ℓ).A ≃ Fin mkA) (ec : (b.inside ℓ).A ≃ Fin mkC)

/-- The fares at the two inverse orders, using the frame on this label. -/
def orderedFares : OriginalFares scale₁ where
  B := b.B₀
  finiteB := b.finiteB
  ι := b.ι₁
  finiteI := b.finiteI
  J := b.J₀
  α := b.α₀
  η := b.η'
  moving := b.v
  scalar := b.s₀
  marks := fun flag => if flag then Fin mkC else Fin mkA
  finiteMarks := by intro flag; cases flag <;> exact inferInstanceAs (Fintype (Fin _))
  rows := fun flag => by
    cases flag
    · exact fun x => (A).p (ea.symm x)
    · exact fun x => (Z).p (ec.symm x)
  N := terms.N
  pos := terms.pos
  frame := terms.frame
  fin := terms.fin

set_option maxHeartbeats 400000 in
omit [CharZero k] [Algebra.IsAlgebraic ℚ k] [NumberField f.π.F] in
/-- Reindex all estimates by the selected inverse orders. The amounts
of the terminal invoice and the physical table are unchanged. -/
theorem ordered_invoice (rates : PacketRates)
    (hm₂ : (2 : ℝ) ^ y₀.1.val.val.2.2 ≤ scale₁)
    (cost : ListEstimates scale₁ terms b.axes.dep (Fintype.card (RoleSlots.Arc Δ)) b.s₀.P
      (fun wa => ∀ z x, SeedLines.AxisBound b.v z wa
        ⟨(A).p (ea.symm x), (A).b (ea.symm x)⟩)
      (fun wb => ∀ z x, SeedLines.AxisBound b.v z wb
        ⟨(Z).p (ec.symm x), (Z).b (ec.symm x)⟩)
      rates (H) (commonHeight w₁.w P) a.plan.env.F)
    (last : b.LastInvoice hn ℓ terms) :
    Nonempty (b.Invoice hn ℓ rates (b.orderedFares ℓ terms ea ec)) :=
  ⟨{ tariff := terms.tariff
     plan := terms.plan
     same := cost.same
     hk := cost.hk
     dep := cost.dep
     card := cost.card
     lead := listed_ranges (b.lead ℓ).p b.s₀ ea
     inside := listed_ranges (b.inside ℓ).p b.s₀ ec
     depth := cost.depth
     charged := cost.charged
     arcHeight := cost.arcHeight
     commonHeightBound := cost.commonHeightBound
     geom := cost.geom
     inverse := cost.inverse
     inv := terms.inv
     invCost := cost.invCost
     amount := cost.amount
     positive := cost.positive
     total := cost.total
     moved := cost.moved
     movedCost := cost.movedCost
     arcAxes := fun wa ha z => all_rows ea
       (fun x => SeedLines.AxisBound b.v z wa ⟨(b.lead ℓ).p x, (b.lead ℓ).b x⟩)
       (cost.arcAxes wa ha z)
     commonAxes := fun wb hb z => all_rows ec
       (fun x => SeedLines.AxisBound b.v z wb ⟨(b.inside ℓ).p x, (b.inside ℓ).b x⟩)
       (cost.commonAxes wb hb z)
     hm₂ := hm₂
     x := last.bill.x
     y := last.bill.y
     l₀ := last.bill.l₀
     u := last.bill.u
     regular := last.bill.regular
     hx := last.bill.hx
     hy := last.bill.hy
     hu := last.bill.hu
     meshX := last.bill.meshX
     meshY := last.bill.meshY
     offset := last.bill.offset
     lastA := last.lastA
     lastB := last.lastB
     clock := last.bill.clock
     shared := last.bill.shared
     pure := last.bill.pure }⟩

end IssuedBelts
end DirectCommon
end PreparedPlan
end
end SectionConjecture.LogBound.TorusLevels
