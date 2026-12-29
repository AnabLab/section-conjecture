import SectionConjecture.LogBound.TorusLevels.IssuedBelts
import SectionConjecture.LogBound.TorusLevels.TicketPayment

/-!
# Payment on the two original H ticket lists

Keep both actual lists over a single moving and scalar preparation. An
occurrence belongs to the order on its own list. The prescribed design
and both positions determine the H day without a new choice of program.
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
set_option quotPrecheck false in
local notation "ord₁" => (2 ^ (OperandPairs.orders hn y₀).taylor : ℕ)

set_option maxHeartbeats 400000 in
set_option genInjectivity false in
set_option genSizeOfSpec false in
/-- Data for the two charge comparisons, before choosing a length on the
tail. The offset allowances are parameters so they can be fixed uniformly.
The clock is paid at height one and the inside at the common height. -/
structure Charges where
  I₁ : Type
  J₁ : Type
  L₁ : Type
  [fi : Fintype I₁]
  [fj : Fintype J₁]
  [fl : Fintype L₁]
  tbl : PacketTable I₁ J₁ L₁
  pool : I₁
  plan : J₁
  C₀ : ℝ
  paid : tbl.rates.Paid scale₁ g
  hC₀ : 0 < C₀
  hSs : b.axes.dep.Ss.val = C₀ * scale₁
  hSm : b.axes.dep.Sm.val = C₀ * scale₁
  haux : b.axes.dep.auxiliary.val = C₀ * scale₁
  hfloor : tbl.rates.floor ≤ b.axes.dep.pitchFloor C₀
  he : tbl.rates.floor ≤ b.axes.dep.error.val
  htime : tbl.rates.floor ≤ b.axes.dep.time.val
  card : (Fintype.card (RoleSlots.Arc Δ) : ℝ) ≤ a.plan.env.F
  hpA : (A).pointCharge.offset ≤ U₁
  hsA : (A).seedCharge.offset ≤ U₂
  hpB : (Z).pointCharge.offset ≤ U₁
  hsB : (Z).seedCharge.offset ≤ U₂ + U₃
  depth : ℕ
  B₁ : ℝ
  pool₀ : b.s₀.P.Charged depth B₁ (tbl.pools pool)
  poolA : B₁ ≤ H
  poolB : B₁ ≤ commonHeight w₁.w P
  wa : HodgeBounds.CompositeHeights.Airy qbar
  wb : HodgeBounds.CompositeHeights.Airy qbar
  wa₀ : tbl.rates.Covers scale₁ ((Emb.mean qbar wa.val + 1) / 1)
  wb₀ : tbl.rates.Covers scale₁ ((Emb.mean qbar wb.val + 1) / commonHeight w₁.w P)
  ca : ∀ z x, SeedLines.AxisBound b.v z wa ⟨(A).p x, (A).b x⟩
  cb : ∀ z x, SeedLines.AxisBound b.v z wb ⟨(Z).p x, (Z).b x⟩
  x : (A).Y
  y : (A).Y
  l₀ : ℕ
  N : ℕ
  [positive : NeZero N]
  A₀ : Type
  [fa : Fintype A₀]
  u : GrowthBudget (A).L (A).depth
  regular : GrowthBudget (A).L (A).depth
  hm₂ : (2 : ℝ) ^ y₀.1.val.val.2.2 ≤ scale₁
  hx : N * l₀ = ((A).depth x : ℕ)
  hy : N * l₀ = ((A).depth y : ℕ)
  hu : ∀ v σ, u.b v σ = ScalarGates.unitCost v N A₀ ord₁
    ((A).depth x) ((A).depth y) l₀ l₀
  meshX : Real.log ((A).depth x : ℕ) ≤ tbl.rates.mesh * ordinary r.window.toBand scale₁
  meshY : Real.log ((A).depth y : ℕ) ≤ tbl.rates.mesh * ordinary r.window.toBand scale₁
  frame : frameBound N A₀ ≤ U₃
  Cr : ℝ
  hCr : 1 ≤ Cr
  copies : Cr ≤ tbl.regular plan * (1 + Real.log scale₁) ^ tbl.regDegree plan
  ht : regular.offset ≤ Cr * ((1 + 2 ^ (OperandPairs.orders hn y₀).taylor) * (scale₁ : ℝ))
  lastA : (A).last = (rampPrice ord₁ x y l₀ N u).merge (regular.dilate (tbl.extra plan))
  lastB : (Z).last = 0
  cost : ∀ z : (A).Y,
    let X := if z = (b.arc ℓ).order RoleSlots.time then (1 : ℝ) else H
    tbl.rates.Covers scale₁ ((u.slope z + 1) / X) ∧
    tbl.rates.Covers scale₁ ((regular.slope z + 1) / X)

attribute [local instance] Charges.fi Charges.fj Charges.fl Charges.positive Charges.fa

set_option maxHeartbeats 400000 in
omit [CharZero k] [Algebra.IsAlgebraic ℚ k] [NumberField f.π.F] in
/-- Fit the two priced lists at exactly their original day and label. -/
theorem paid (c : b.Charges hn ℓ g U₁ U₂ U₃) :
    b.day.Paid hn g ℓ (U₁, U₂ + U₃) :=
  HDay.paid_from_tickets a hi P T₀ η₀ n j ν y₀ b.axes b.design b.lead b.inside b.arc b.common
    hn ℓ c.tbl c.pool c.plan c.paid c.hC₀ c.hSs c.hSm c.haux c.hfloor c.he c.htime c.card
    c.hpA c.hsA c.hpB c.hsB c.pool₀ c.poolA c.poolB
    (fun x => ⟨(A).p x, (A).b x⟩) (fun x => ⟨(Z).p x, (Z).b x⟩)
    (fun _ => rfl) (fun _ => rfl) c.wa c.wb c.wa₀ c.wb₀ c.ca c.cb
    c.x c.y c.l₀ c.N c.A₀ c.u c.regular c.hm₂ c.hx c.hy c.hu c.meshX c.meshY c.frame
    c.hCr c.copies c.ht c.lastA c.lastB c.cost

end IssuedBelts
end DirectCommon
end PreparedPlan
end
end SectionConjecture.LogBound.TorusLevels
