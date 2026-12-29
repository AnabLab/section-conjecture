import SectionConjecture.LogBound.CostedLists.WireTariff
import SectionConjecture.LogBound.PriceChange.OriginalFares
import SectionConjecture.LogBound.TorusLevels.IssuedCharges

/-!
# Invoice of the two physical H lists

Trchoice 34–107 and trcal 194–258. At a label keep the original fees,
the actual position to lift comparisons and the unscaled terminal
estimates. The resulting offsets are independent of the length.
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


open TorusSelection.Coverage.HReading
open PadicSchanuel.Polylogarithm Real

set_option maxHeartbeats 400000 in
set_option genInjectivity false in
set_option genSizeOfSpec false in
/-- Entries read on one label. The price data prescribe the rate table.
The pointwise comparisons only need the wire expressions at the two
actual positions. The lift budget includes the moved ink. -/
structure Invoice (rates : PacketRates) (p₀ : OriginalFares scale₁) where
  tariff : WireTariff
  same : rates = tariff.table.rates
  plan : tariff.paths
  hk : 1 ≤ (scale₁ : ℝ)
  dep : b.axes.dep = RoleSlots.Depths.atPitch tariff.cusp tariff.delta tariff.time
    scale₁ b.axes.dep.a tariff.hc tariff.hd tariff.ht (zero_lt_one.trans_le hk)
  card : (Fintype.card (RoleSlots.Arc Δ) : ℝ) ≤ a.plan.env.F
  lead : p₀.Listed false (A).p b.s₀
  inside : p₀.Listed true (Z).p b.s₀
  depth : ℕ
  charged : b.s₀.P.Charged depth (1 + log scale₁) tariff.pool
  arcHeight : 1 + log scale₁ ≤ H
  commonHeightBound : 1 + log scale₁ ≤ commonHeight w₁.w P
  geom : 0 ≤ tariff.geom
  inverse : 0 ≤ tariff.inverse
  inv : HodgeBounds.CompositeHeights.Airy qbar
  invCost : Emb.Budget inv.val tariff.inverse
  amount : tariff.lifts → ℝ
  positive : ∀ z, 0 ≤ amount z
  total : ∀ z, amount z + tariff.pool +
    (Radial.archRate tariff.prime tariff.coeff tariff.L + 4) + tariff.geom + 4 ≤ tariff.amount z
  moved : tariff.lifts → HodgeBounds.CompositeHeights.Airy qbar
  movedCost : ∀ z, Emb.Budget (moved z).val (amount z * (1 + log scale₁) * commonHeight w₁.w P)
  arcAxes : ∀ wa, tariff.ArcBound scale₁ b.s₀.P inv wa →
    ∀ z x, SeedLines.AxisBound b.v z wa ⟨(A).p x, (A).b x⟩
  commonAxes : ∀ wb, tariff.InsideBound scale₁ b.s₀.P moved wb →
    ∀ z x, SeedLines.AxisBound b.v z wb ⟨(Z).p x, (Z).b x⟩
  x : (A).Y
  y : (A).Y
  l₀ : ℕ
  u : GrowthBudget (A).L (A).depth
  regular : GrowthBudget (A).L (A).depth
  hm₂ : (2 : ℝ) ^ y₀.1.val.val.2.2 ≤ scale₁
  hx : p₀.N * l₀ = ((A).depth x : ℕ)
  hy : p₀.N * l₀ = ((A).depth y : ℕ)
  hu : ∀ v σ, u.b v σ = ScalarGates.unitCost v p₀.N p₀.frame ord₁
    ((A).depth x) ((A).depth y) l₀ l₀
  meshX : log ((A).depth x : ℕ) ≤ tariff.table.rates.mesh * ordinary r.window.toBand scale₁
  meshY : log ((A).depth y : ℕ) ≤ tariff.table.rates.mesh * ordinary r.window.toBand scale₁
  offset : regular.offset ≤ 70 * (Fintype.card (tariff.shape plan).Q + 1 : ℝ) *
    ((1 + 2 ^ (OperandPairs.orders hn y₀).taylor) * (scale₁ : ℝ))
  lastA : (A).last = (rampPrice ord₁ x y l₀ p₀.N u).merge
    (regular.dilate (Fintype.card (tariff.shape plan).Q))
  lastB : (Z).last = 0
  clock : ∀ wa, tariff.ArcBound scale₁ b.s₀.P inv wa →
    u.slope ((b.arc ℓ).order RoleSlots.time) ≤ Emb.mean qbar wa.val
  shared : ∀ z, z ≠ (b.arc ℓ).order RoleSlots.time →
    (u.slope z + 1) / H ≤
      PacketTable.stationary tariff.shape tariff.ramp plan tariff.table.rates.mesh +
      tariff.motion scale₁ plan
  pure : ∀ z,
    let X := if z = (b.arc ℓ).order RoleSlots.time then (1 : ℝ) else H
    (regular.slope z + 1) / X ≤
      PacketTable.stationary tariff.shape tariff.ramp plan tariff.table.rates.mesh +
      tariff.motion scale₁ plan

namespace Invoice

variable {b hn ℓ} {rates : PacketRates} {p₀ : OriginalFares (r.round.k i : ℝ)}
    (iv : b.Invoice hn ℓ rates p₀)

set_option maxHeartbeats 400000 in
omit [CharZero k] [Algebra.IsAlgebraic ℚ k] [NumberField f.π.F] in
private theorem slopes (wa : HodgeBounds.CompositeHeights.Airy qbar) (h : iv.tariff.ArcBound scale₁ b.s₀.P iv.inv wa)
    (paid : iv.tariff.table.rates.Covers scale₁ ((Emb.mean qbar wa.val + 1) / 1)) (z : (A).Y) :
    let X := if z = (b.arc ℓ).order RoleSlots.time then (1 : ℝ) else H
    iv.tariff.table.rates.Covers scale₁ ((iv.u.slope z + 1) / X) ∧
    iv.tariff.table.rates.Covers scale₁ ((iv.regular.slope z + 1) / X) := by
  have hH := (le_add_of_nonneg_right (log_nonneg iv.hk)).trans iv.arcHeight
  have hX : 1 ≤ if z = (b.arc ℓ).order RoleSlots.time then (1 : ℝ) else H := by
    split
    · exact le_rfl
    · exact hH
  refine ⟨?_, (iv.tariff.moving_axis scale₁ iv.plan iv.hk hX (iv.pure z)).1⟩
  split
  next hz =>
    rw [hz]
    exact (iv.tariff.clock_axis scale₁ wa (iv.u.slope_nonneg _) (iv.clock wa h) paid).1
  next hz => exact (iv.tariff.moving_axis scale₁ iv.plan iv.hk hH (iv.shared z hz)).1

set_option maxHeartbeats 400000 in
include iv in
/-- Read the original tariffs at the rate paid by the prepared plan.
The two offsets are computed on the fixed rows, before choosing a length. -/
theorem charges {g : ℝ} (pay : rates.Paid scale₁ g) :
    Nonempty (b.Charges hn ℓ g p₀.first p₀.second p₀.third) := by
  have hp := p₀.offsets iv.lead
  have hs := p₀.offsets iv.inside
  have hk : 0 < (scale₁ : ℝ) := zero_lt_one.trans_le iv.hk
  have hH := (le_add_of_nonneg_right (log_nonneg iv.hk)).trans iv.commonHeightBound
  obtain ⟨wa, wb, wa₀, wb₀, ca, cb⟩ := iv.tariff.on_lists scale₁ b.s₀.P
    (by exact_mod_cast hk) iv.geom iv.inverse iv.depth iv.charged iv.inv iv.invCost hH iv.amount
    iv.positive iv.total iv.moved iv.movedCost
  have pitch := iv.tariff.pitch (α := b.axes.dep.a) hk
  rw [iv.same] at pay
  refine ⟨{
    I₁ := Unit
    J₁ := iv.tariff.paths
    L₁ := Option (iv.tariff.paths ⊕ Option Empty)
    tbl := iv.tariff.table
    pool := ()
    plan := iv.plan
    C₀ := iv.tariff.cusp
    paid := pay
    hC₀ := iv.tariff.hc
    hSs := by rw [iv.dep]; rfl
    hSm := by rw [iv.dep]; rfl
    haux := by rw [iv.dep]; rfl
    hfloor := by rw [iv.dep]; exact pitch.1
    he := by rw [iv.dep]; exact pitch.2.1
    htime := by rw [iv.dep]; exact pitch.2.2.1
    card := iv.card
    hpA := (A).pointCharge_offset.le.trans hp.1
    hsA := (A).seedCharge_offset.le.trans hp.2
    hpB := (Z).pointCharge_offset.le.trans hs.1
    hsB := (Z).seedCharge_offset.le.trans (hs.2.trans (le_add_of_nonneg_right (le_max_left ..)))
    depth := iv.depth
    B₁ := 1 + log scale₁
    pool₀ := iv.charged
    poolA := iv.arcHeight
    poolB := iv.commonHeightBound
    wa := wa
    wb := wb
    wa₀ := wa₀
    wb₀ := wb₀
    ca := iv.arcAxes wa ca
    cb := iv.commonAxes wb cb
    x := iv.x
    y := iv.y
    l₀ := iv.l₀
    N := p₀.N
    A₀ := p₀.frame
    u := iv.u
    regular := iv.regular
    hm₂ := iv.hm₂
    hx := iv.hx
    hy := iv.hy
    hu := iv.hu
    meshX := iv.meshX
    meshY := iv.meshY
    frame := le_max_right ..
    Cr := 70 * (Fintype.card (iv.tariff.shape iv.plan).Q + 1 : ℝ)
    hCr := by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (iv.tariff.shape iv.plan).Q)]
    copies := (iv.tariff.regular scale₁ iv.plan).2
    ht := iv.offset
    lastA := iv.lastA
    lastB := iv.lastB
    cost := iv.slopes wa ca wa₀
  }⟩

end Invoice
end IssuedBelts
end DirectCommon
end PreparedPlan
end
end SectionConjecture.LogBound.TorusLevels
