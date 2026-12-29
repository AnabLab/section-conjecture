import SectionConjecture.LogBound.TorusLevels.ResetBridge
import SectionConjecture.LogBound.TorusLevels.IssuedEntries

/-!
# The panel inputs fixed at issue

Trchoice 348–425 and trsync 102–115. The scheduled panel (`scheduledPanel`) is installed after
the sample with the plan, pick and costs of the reserved menu entry of its reading. The issued
extension of the same reading (`IssuedEntries.ext`) is fixed before the sample. Here the
extension records the issue-time data that both sides share: the unscaled costs, the plan, the
pick, and the fit, tree and constants taken from them (`ResetExtension.Planned`). When the
producer builds the extension from the reserved menu entry, every field is `rfl`.

`ResetExtension.bank_planned` then reads the extension's bank as the bank compiled from the
panel's data, with the plan-derived data (fit, tree, `q`, `C`, `K`, `ζ`, menus, costs) supplied
by the record. What remains are the data typed by the sample's array, which can't exist at
issue: the chart route (embedding, depths, slots, winds, shifts), the window, sizes and order of
the packet, and the observed entries (`hx`, compared with `resetEntry` of the sample's pairs in
`entries_on_packet`). `IssuedEntries.actual_on_panel` is the same statement for the actual bank
of the issued entries.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound

noncomputable section

namespace SeedEstimates.ArchSlice

open Filter OAI.Analysis.Harmonic
open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost Construction JointPlan Flags
open VolumeComparison HodgeBounds.DiagramBounds
open ProductDisks BoundaryCosts HodgeBounds
open ArchProducts FinitePanels PassiveWindows Schanuel.Pairing
open scoped Alphabet Classical

local instance issuedPanelSky : InterpolationSystem := recovery.sky
attribute [local instance] WindowErrors.Arch.nonzero

open LeafLinks HodgeBounds LeafPlacement LeafTemplates
open BoundaryCosts.Physical
open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Schanuel.ThermalPrice PriceChange PriceBounds PeriodBounds.ExactCosts Arith
open Flags.PhaseTests ScalarSteps
open scoped Grid

local instance issuedPanelRecentering : GlobalRecentering := GlobalRecentering.holds
attribute [local instance] mask_full Sampling.full Arena.Facts.holds
open Groups Puiseux FullRows LeafGates ArchOutput OperandSheets CostedLists PriceRows

open MarkedCatalogue

/-- **The plan of an issued extension** (trchoice 348–425, trsync 102–115): the unscaled
costs, the plan at scale one and the pick from which the extension's fit, tree and constants
are taken. The scheduled panel is installed with the plan, pick and costs of the reserved menu
entry (`scheduledPanel`); an extension built from that entry has these fields by `rfl`. -/
structure ResetExtension.Planned {F : OccurrenceFormat} {k J α : ℝ} {A : Type} [Fintype A]
    {B : Type} {index : A ≃ B} {x : B → F.Entry k J α} {route : DayRoute F x}
    {m nRaw W : ℕ} [NeZero W] {sizes : ℕ → ℕ} [∀ z, NeZero (sizes z)]
    {N : ℕ} {order : Fin N ≃ A × Fin W}
    (u : ResetExtension index x route m nRaw W sizes order) where
  /-- The costs of the reference positions at scale one. -/
  costs : F.R → List ℝ
  /-- The number of jobs of the plan. -/
  E : ℕ
  /-- The closeness bound of the plan. -/
  β : ℝ
  /-- The plan of the pair at scale one. -/
  plan : PairPlan F.m F.m' costs E E β
  /-- The picked reference position. -/
  pick : F.R
  /-- The scale is positive. -/
  pos : 0 < k
  /-- The costs of the format are the scaled costs. -/
  scaled : F.r = fun z => (costs z).map (k * ·)
  /-- The temperature of the extension is the scaled temperature of the plan. -/
  t : u.t = k * plan.T
  /-- The fit of the extension is the scaled fit of the plan. -/
  fit : HEq u.fit (scaled_pair_fits plan.fit pos)
  /-- The tree of the extension is the leaf at the pick. -/
  tree : u.tree = .leaf pick
  /-- The copy depth is that of the plan. -/
  q : u.q = plan.q
  /-- The rate constant is that of the plan. -/
  C : u.C = plan.C
  /-- The gate allowance is that of the plan. -/
  K : u.K = plan.K
  /-- The closeness constant is that of the plan. -/
  ζ : u.ζ = plan.ζ

set_option maxHeartbeats 400000 in
/-- **The bank of a planned extension at the data of a panel** (trchoice 348–425). The
plan-derived data (fit, tree, constants, menus and costs) come from the record `pl`; the other
data are those of `ResetExtension.bank_heq`. -/
theorem ResetExtension.bank_planned {F : OccurrenceFormat} {k J α : ℝ} {A : Type} [Fintype A]
    {B : Type} {index : A ≃ B} {x : B → F.Entry k J α} {route : DayRoute F x}
    {m nRaw W : ℕ} [NeZero W] {sizes : ℕ → ℕ} [∀ z, NeZero (sizes z)]
    {N : ℕ} {order : Fin N ≃ A × Fin W}
    (u : ResetExtension index x route m nRaw W sizes order) (pl : u.Planned)
    (obs : ∀ j : A, Σ p : HRead (u.issued j).data.moving, p.moving.Chart F.Y)
    (same : ∀ j : A, HRead.SameUnits (B := (u.issued j).data.B)
      (k := k) (J := J) (α := α) (v := (u.issued j).data.moving) (ι := (u.issued j).data.ι)
      (u.issued j).left F.η (m + 3) nRaw u.φ route.p (obs j) (u.issued j).original)
    {k' J' α' η' : ℝ} {n' : ℕ} {M' : Reg ℕ} {i' : ℕ} {Y' L' : Type} [instY' : Fintype Y']
    [instL' : Field L'] [NumberField L'] {A' : Type} [Fintype A'] {P' : ℕ} [NeZero P']
    {d' : ℕ → ℕ} [∀ i, NeZero (d' i)] (pos' : 0 < k')
    {φ' : L' →+* qbar} {depth' : Y' → ℕ+} {S' : Y' → ℝ} {last' : GrowthBudget L' depth'}
    {o' : ℕ} {slot' : Y' ↪ Fin o'} {wind' : Y' → ℕ+} {shift' : Y' → Circle} {N' : ℕ}
    {order' : Fin N' ≃ A' × Fin P'}
    {x' : A' → ResetEntry k' J' α' η' n' M' i' F.m F.m' (fun z => (pl.costs z).map (k' * ·))
      Y' L'}
    (hk : k = k') (hJ : J = J') (hα : α = α') (hη : F.η = η') (hn : m + 3 = n')
    (hM : u.mode = M') (hi : nRaw = i') (hY : F.Y = Y') (hL : F.L = L')
    (hfield : HEq F.field instL') (hA : A = A') (hP : W = P') (hd : sizes = d')
    (hφ : HEq u.φ φ') (hdepth : HEq route.p depth') (hS : HEq route.S S')
    (hlast : HEq u.last last') (ho : route.o = o') (hslot : HEq route.slot slot')
    (hwind : HEq route.wind wind') (hshift : HEq route.shift shift') (hN : N = N')
    (horder : HEq order order') (hx : HEq (fun j => (u.issued j).atObservation (obs j)) x') :
    HEq u.bank
      (ResetEntry.banks P' d' (scaled_pair_fits pl.plan.fit pos') (.leaf pl.pick) pl.plan.q
        pl.plan.hc pl.plan.K pl.plan.hz φ' S' last' slot' wind' shift' order' x') := by
  subst hk
  exact u.bank_heq obs same rfl hJ hα hη hn hM hi rfl rfl rfl (heq_of_eq pl.scaled) hY hL hfield
    hA hP hd pl.t pl.C pl.ζ pl.fit (heq_of_eq pl.tree) pl.q pl.K hφ hdepth hS hlast ho hslot
    hwind hshift hN horder hx

end SeedEstimates.ArchSlice

end

end SectionConjecture.LogBound


noncomputable section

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
local instance issuedPanelLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {d : ℕ} {Y : Roof qbar Set.univ}

open MarkedAgreement MarkedTransfer MarkedLimits
open RowAssembly.Lists

variable {place : Reverse.Place p} {pair : Pair p Y}
  {he : A.rate.exponent + A.exponent ≤ C₁}

open Construction ProductDisks PassiveWindows
open OAI.AlgebraicGeometry.ZilberPink.Nonstandard

local instance issuedPanelDigit : Digit := ⟨2, Nat.prime_two⟩
local instance issuedPanelArena : Arena.Facts := Arena.Facts.holds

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

variable (c : a.DirectCommon U₁ lifts i hi P d)

open SeedEstimates.ArchSlice

variable {c} {κ J α : ℝ} {Sd : Type} {hall : Sd → MarkedSystems.Hall}
  {frames : ∀ s, MarkedCharts.SeedFrames (hall s)}
  {levels : Request (2 * f.π.a) d → a.plan.Active → Sd → ℕ}
  {reserved : Request (2 * f.π.a) d → a.plan.Active → ∀ τ : LogBound.Test,
    τ ≠ LogBound.Test.H → P.Label → EntryPrograms κ J α → Prop}

/-- **What the ordinary producer records at issue for the panel** (trchoice 348–425): the plan
of every extension of the issued entries (`ResetExtension.Planned`), taken from the reserved menu
entry of its reading. -/
def IssuedEntries.Planned (x : c.IssuedEntries κ J α frames levels reserved) : Type :=
  ∀ n j (hn : c.counts.start j ≤ n) ν y τ (hτ : τ ≠ LogBound.Test.H) ℓ,
    (x.ext n j hn ν y τ hτ ℓ).Planned

end DirectCommon
end PreparedPlan
end
end SectionConjecture.LogBound.TorusLevels
end
