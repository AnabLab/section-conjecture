import SectionConjecture.LogBound.TorusExpansion.SeedReceipt
import SectionConjecture.LogBound.TorusLevels.DirectCommon

/-!
# Register the seed orders of the actual banks

Trmark 188–219 and trmean 190–268. Use the same spread, windows,
delay and two sets of gates that the common design issues. At every
raw key the H axes themselves supply the orders for the receiver.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusExpansion.Interpolation

noncomputable section

open SAV Filter Topology OAI.NumberTheory.Transcendence Arith
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Vertical Division Complexity
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection.Geometry TorusCharts Counterexample.Original.Charts TorusSamples InverseChart
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds VolumeComparison Puiseux
open MovingGates MarkedCharts Specialize LocalSplitting
open LocalSplitting.Receiver LocalSplitting.Receiver.Pullback
open Real (exp log)
open scoped Classical
attribute [local instance] Counterexample.Coordinates.completedAlgebra FixedField.number

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k]
  [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {o : x.Original}
  {σ ρ τ : Type} [Finite σ] [Finite ρ] [Finite τ]
  {I : Finset (PadicAlgCl p)} {K₀ : IntermediateField ℚ k} {R : ℕ}

variable {c : x.Coordinates} {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ}
variable {l : o.Charts f.π.toProjector}
  {u : σ → l.T.R} {z : ρ → l.T.R} {T : Tower l.sectionAtZero u}
  {V : TorusCharts.Values l.T τ} {A₀ : Patch T (PadicAlgCl p)} {B₀ : Disk l.T ℂ_[p]}
  {hv : V.Fits B₀} {hw : Nested A₀ B₀}
  {ν : Parameters l.T.origin u} {m₀ : ℕ}
  {Q : ArcInput (Reserved.points (Slots σ ρ f.π.a) τ) K₀ I R}
  {A : OnTower Q.ground hv hw z ν m₀}
  {s : l.Multiple} {d : LocalData A₀ z I s} {c₀ : ℕ}

attribute [local instance] PairPatch.ring PairPatch.alg

open TraceCharts LevelTorsors

variable [IsAlgClosed k]
  {nᵣ N : ℕ} {Vᵣ : Universal (target f.π.toProjector) nᵣ} {Uᵣ : ScalarOpen Vᵣ.family}
  {Kᵣ Lᵣ : Type} [Field Kᵣ] [Field Lᵣ] [Algebra (MvPolynomial (Fin nᵣ) Uᵣ.C.R) Kᵣ]
  [Algebra Kᵣ Lᵣ] {Bᵣ : TorusCharts.Centre Uᵣ N Kᵣ Lᵣ}
  {Sd : Type} {Jᵣ Iᵣ Hᵣ : Sd → Type} {D : ∀ t, Bᵣ.Paths (Jᵣ t) (Iᵣ t) (Hᵣ t)}
  {σᵣ : k →+* ℂ} {sᵣ : Vᵣ.family.Normalized l.T} {ι : Type} {zᵣ : ι → l.T.R}
  {C : (Centre.Paths.jointPaths D).OnCover sᵣ zᵣ σᵣ}
  [Module.Finite (Localization.Away C.P.d) (C.P.Cover Bᵣ.ring)]
  (lines : SeedLines C) [∀ t, Fintype (Jᵣ t)] [∀ t, DecidableEq (Jᵣ t)]

variable (B : PairPatch l.T C.P.d (u ∘ ν.index) ν.coord)
open PeriodBounds.ExactCosts MarkedDraws MarkedCentres MarkedTransfer MarkedAgreement
open Marking AffinePackets Fibres AffinePackets.Graph.Extensions
attribute [local instance] Packet.ground Packet.tower

variable {E : IntermediateField f.π.F ℂ_[p]} {Dg : s.Ring c}
  {W : Set (Dg.S → ℂ_[p])}
  {Zp : MarkedJets.Preparation T z} {H : Dg.ListOnOpen z Zp.rate Zp.field Zp.exponent}

open TorusLevels Equations JetHeight
variable [Algebra.IsAlgebraic ℚ k]
open MarkedCentres PriceRows Scales TorusCharts
attribute [local instance] Minors.field Minors.number Minors.finite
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
local instance ledgerLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds
open Construction ProductDisks PassiveWindows
open OAI.AlgebraicGeometry.ZilberPink.Nonstandard

local instance ledgerDigit : Digit := ⟨2, Nat.prime_two⟩
local instance ledgerArena : Arena.Facts := Arena.Facts.holds

open TraceCharts.SpreadSheets JointPlan.Centres OperandLetters PriceChange.RoleSlots
attribute [local instance] TraceCharts.SpreadSheets.domain JointPlan.Centres.fibreFintype
  JointPlan.Centres.LiftPairing.fibreNonempty

variable [IsDomain Bᵣ.ring] [Nontrivial (C.P.Cover Bᵣ.ring)]
  [Module.Free (Localization.Away C.P.d) (C.P.Cover Bᵣ.ring)]
  [Algebra.Etale (Localization.Away C.P.d) (C.P.Cover Bᵣ.ring)]
  [Fintype σ] [Fintype ρ] [Fintype Sd]
  (H₀ : B.RightData) (Y : Interpolation A c₀ d) (st : Stages f C₁)
  {t i dq : ℕ} {U₀ : Opens Dg} {w₁ : Working U₀} {z₀ : Regime}
  (a : PreparedPlan st E B₀ t w₁ z₀) (hi : a.plan.threshold ≤ i)
  (P : Packet st E Dg B₀ U₀.W t i w₁.w.q)
  (Ce : ∀ l : P.Label, Centre P l H)
  (R₀ ε δ : ℝ) (F : ∀ t, SeedFrames (lines.line t).cage.W)
  (b₀ : Sd → ℕ) (h₀ : ∀ t, 1 ≤ b₀ t) (C₀ : ℕ)
  (lifts : ℕ+) {roof : Roof qbar Set.univ}


set_option maxHeartbeats 400000 in
/-- Before any event is inspected, record the two orders of the points
and identify the full spread at every request with that of the banks. -/
structure SeedLedger
    (common : a.DirectCommon (SpreadSheets.Base (C.P.fromSpread Bᵣ.ring)) lifts i hi P dq) where
  points : SeedPoints lines B H₀ Y st P Ce R₀ ε δ F b₀ h₀ C₀
  levels : Request (2 * f.π.a) dq → a.plan.Active → Sd → ℕ
  e : Request (2 * f.π.a) dq → a.plan.Active → ℕ+
  he : ∀ rq y t, Nat.card (GL (F t).I (ZMod (2 ^ levels rq y t))) ∣ (e rq y).val
  hb : ∀ rq alt t, b₀ t ≤ levels rq alt t
  dvd : ∀ rq alt, ∃ a : ℕ, (e rq alt).val ∣ C₀ * 2 ^ a
  five : Request (2 * f.π.a) dq → a.plan.Active → Five
  ξc : C.P.Cover Bᵣ.ring →+* ℂ
  spread : common.spread = (SeedLines.AtOrder.issueFactors lines
    (fun _ _ => F) levels e he five).family.spread ξc
  E₀ : IntermediateField ℚ qbar
  hE : ∀ x, Q.ground.φ x ∈ E₀
  E₁ : IntermediateField ℚ qbar

variable {lines B H₀ Y st a hi P Ce R₀ ε δ F b₀ h₀ C₀ lifts}
  {c₁ : a.DirectCommon (SpreadSheets.Base (C.P.fromSpread Bᵣ.ring)) lifts i hi P dq}
  {r₀ : ℕ} {charge : ℝ} {V₀ : IntermediateField ℚ qbar} [FiniteDimensional ℚ V₀]
  (w : SeedLedger lines B H₀ Y st a hi P Ce R₀ ε δ F b₀ h₀ C₀ lifts c₁)
  (ord : c₁.Ordinary) (h : c₁.HBlocks (Division.Slots σ ρ f.π.a) r₀ charge V₀)
  (cover : PreparedPlan.DirectCommon.Slices ord h roof)

set_option maxHeartbeats 400000 in
/-- The entry and all the order maps are taken from this direct issue. -/
def SeedLedger.receipt :
    SeedReceipt lines B H₀ Y st a hi P Ce R₀ ε δ F b₀ h₀ C₀ lifts
      (PreparedPlan.DirectCommon.directIssue ord h cover).framed.issue where
  points := w.points
  levels := w.levels
  e := w.e
  he := w.he
  hb := w.hb
  dvd := w.dvd
  five := w.five
  ξc := w.ξc
  delay := c₁.delay
  hk := one_lt_two.trans_le (P.two w₁.w)
  terms := by
    haveI := TraceCharts.SpreadSheets.domain (C.P.fromSpread Bᵣ.ring)
    exact congrArg (fun spread => (PreparedPlan.FramesAt.table (SpreadFrames.generic spread)
      lifts).terms c₁.delay (one_lt_two.trans_le (P.two w₁.w))) w.spread
  ord n j hn rq y := (h.axes n j hn rq y).ord
  E₀ := w.E₀
  hE := w.hE
  E₁ := w.E₁

end
end SectionConjecture.LogBound.TorusExpansion.Interpolation
