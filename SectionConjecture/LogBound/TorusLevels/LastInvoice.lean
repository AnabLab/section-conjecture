import SectionConjecture.LogBound.CostedLists.WireTariff
import SectionConjecture.LogBound.TorusLevels.IssuedCharges

/-!
# Terminal costs for the replay of H

Trchoice 34–107 and trcal 194–258. The two original lists set the
tariff and frame. At the replica length, first price the actual
schedule, then assign this price to the window. The common list
keeps zero terminal cost.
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


open PadicSchanuel.Polylogarithm Real

/-- Schedule and frame for the terminal ramp, fixed per label
before replication. The inverse estimate is the one used on the arc. -/
structure LabelTerms where
  tariff : WireTariff
  plan : tariff.paths
  inv : HodgeBounds.CompositeHeights.Airy qbar
  N : ℕ
  [pos : NeZero N]
  frame : Type
  [fin : Fintype frame]

attribute [instance] LabelTerms.pos LabelTerms.fin


set_option genInjectivity false in
set_option genSizeOfSpec false in
/-- The estimate on the original arc coordinates at a specified
Taylor order, before constructing either bank. -/
structure TerminalEstimate (t : LabelTerms) (k₀ : ℕ) (baseHeight major : ℝ)
    (pool : Pool) {Y₁ : Type} [Fintype Y₁] (L₁ : Type) [Field L₁] [NumberField L₁]
    (mesh : Y₁ → ℕ+) (clk : Y₁) (taylor : ℕ) where
  x : Y₁
  y : Y₁
  l₀ : ℕ
  u : GrowthBudget L₁ mesh
  regular : GrowthBudget L₁ mesh
  hx : t.N * l₀ = (mesh x : ℕ)
  hy : t.N * l₀ = (mesh y : ℕ)
  hu : ∀ v σ, u.b v σ = ScalarGates.unitCost v t.N t.frame (2 ^ taylor)
    (mesh x) (mesh y) l₀ l₀
  meshX : log (mesh x : ℕ) ≤ t.tariff.table.rates.mesh * baseHeight
  meshY : log (mesh y : ℕ) ≤ t.tariff.table.rates.mesh * baseHeight
  offset : regular.offset ≤ 70 * (Fintype.card (t.tariff.shape t.plan).Q + 1 : ℝ) *
    ((1 + 2 ^ taylor) * (k₀ : ℝ))
  clock : ∀ wa, t.tariff.ArcBound k₀ pool t.inv wa →
    u.slope (clk) ≤ Emb.mean qbar wa.val
  shared : ∀ z, z ≠ clk →
    (u.slope z + 1) / major ≤
      PacketTable.stationary t.tariff.shape t.tariff.ramp t.plan t.tariff.table.rates.mesh +
      t.tariff.motion k₀ t.plan
  pure : ∀ z,
    let X := if z = clk then (1 : ℝ) else major
    (regular.slope z + 1) / X ≤
      PacketTable.stationary t.tariff.shape t.tariff.ramp t.plan t.tariff.table.rates.mesh +
      t.tariff.motion k₀ t.plan

variable {t : LabelTerms} {k₀ : ℕ} {baseHeight major : ℝ}
    {pool : Pool} {Y₁ : Type} [Fintype Y₁] {L₁ : Type} [Field L₁] [NumberField L₁]
    {mesh : Y₁ → ℕ+} {clk : Y₁} {taylor : ℕ}

/-- Use this same budget for WindowCharge.last and the leading invoice. -/
def TerminalEstimate.price
    (d : TerminalEstimate t k₀ baseHeight major pool L₁ mesh clk taylor) :
    GrowthBudget L₁ mesh :=
  (rampPrice (2 ^ taylor) d.x d.y d.l₀ t.N d.u).merge
    (d.regular.dilate (Fintype.card (t.tariff.shape t.plan).Q))

set_option maxHeartbeats 400000 in
set_option genInjectivity false in
set_option genSizeOfSpec false in
/-- Trchoice 34–107 and trcal 194–258. Only the terminal part of the
invoice varies with the day. The replay keeps the common terminal zero
and pays the arc ramp at this day's Taylor order. -/
structure LastInvoice (t : LabelTerms) where
  bill : TerminalEstimate t scale₁ (ordinary r.window.toBand scale₁) (H) b.s₀.P
    (A).L (A).depth ((b.arc ℓ).order RoleSlots.time) (OperandPairs.orders hn y₀).taylor
  lastA : (A).last = bill.price
  lastB : (Z).last = 0

end IssuedBelts
end DirectCommon
end PreparedPlan
end
end SectionConjecture.LogBound.TorusLevels
