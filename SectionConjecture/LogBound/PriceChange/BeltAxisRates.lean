import SectionConjecture.LogBound.CostedLists.PacketTable
import SectionConjecture.LogBound.PriceChange.BeltDepths
import SectionConjecture.LogBound.PriceChange.MovingMarks
import SectionConjecture.LogBound.PriceChange.ScalarMarks

/-!
# The two H charges at a registered axis

Trchoice 34–107. A single scalar pool serves every wire of a reading, even
when they come from different seeds. The clock uses height one. Its price
does not require a scalar or moving majorant at ordinary height.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound

noncomputable section

open Filter OAI.Analysis.Harmonic OAI.NumberTheory.Transcendence
open PeriodBounds VolumeComparison Puiseux Groups
open Schanuel Presentation Circuit CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost Construction JointPlan Flags
open HodgeBounds.DiagramBounds ProductDisks BoundaryCosts HodgeBounds
open FinitePanels Schanuel.Pairing FullRows LeafLinks LeafPlacement LeafTemplates
open BoundaryCosts.Physical LeafGates ArchOutput
open scoped Alphabet Classical OAI.Analysis.Harmonic

local instance ratesAtBeltsSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

namespace SeedEstimates.ArchSlice

open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open ShearCalibration AnnularComparison
open Schanuel.ThermalPrice PriceChange PriceBounds
open scoped Grid Topology

attribute [local instance] mask_full Sampling.full

open OperandSheets CostedLists PriceRows MarkedCatalogue
open OperandLetters PlacementMean RowLaws InternalSheets TraceCharts Topology
open MovingGates SignedSamples Pivot TraceRows

variable {B : Type} [Fintype B] {ι : B → Type} [∀ z, Finite (ι z)]
    {k J α η' : ℝ} (v : Moving ι k J α) (η : ℝ) (s : Program k η' J α)
    (n : ℕ) (M : Reg ℕ) (P : ℕ) [NeZero P] (d : ℕ → ℕ) [∀ i, NeZero (d i)]
    {R : Type} {m m' : Menu} (hm : v.prep.meal.menu = m) (hm' : s.prep.meal.menu = m')
    {t C ζ : ℝ} {r : R → List ℝ} (fit : Fits (Sum.elim (pairSites k m m') r) t)
    (F : SignalTerms.Tree R) (q : ℕ) (hc : 0 < C) (K : ℝ) (hz : 0 < ζ)
    (D : DigitLayout (v.page η n) M (scalarPage s n) (pairSites k m m') r)
    (hw : ((v.page η n).prod (M.prod (scalarPage s n))).Dyadic)
    (i : ℕ)

variable {v η s n M P d hm hm' fit F q hc K hz D hw i}
    {c₀ : RowLaws.Parameters} {hk : 2 ≤ k} {j N : ℕ} {cap δ : ℝ} {env : Envelope}

namespace BeltRows

variable (a : BeltRows v η s n M P d hm hm' fit F q hc K hz D hw i c₀ N hk j cap δ env)

attribute [local instance] Banks.finite Banks.field Banks.number Banks.ports
open Arith

open CompositeHeights (Airy)

/-- At an axis away from the scalar cusp even the unit height suffices.
At the cusp use the charge of the full pool just once. -/
theorem scalar_rate {I J₀ L₀ : Type} [Fintype I] [Fintype J₀] [Fintype L₀]
    (t : PacketTable I J₀ L₀) (r₀ : I) {m₀ : ℕ} {H X : ℝ}
    (pool : s.P.Charged m₀ H (t.pools r₀)) (z : a.Y)
    (hx : 1 ≤ X) (h : z = a.ξ false → H ≤ X) :
    t.rates.Covers k ((a.seedCharge.slope z + 1) / X) := by
  have slope : a.seedCharge.slope z ≤
      if z = a.ξ false then Emb.mean qbar s.P.w.s.val else 0 :=
    s.scalarBudget_marks a.φ n i (s.P.cutback s.d) a.A a.ξ a.depth z
  by_cases hz : z = a.ξ false
  · rw [ite_eq_left hz] at slope
    exact t.pool r₀ pool.budget (h hz) (slope.trans pool.low)
  · rw [ite_eq_right hz] at slope
    exact t.pool r₀ le_rfl hx (slope.trans (by positivity))

/-- A single upper bound at the relevant places covers the actual moving
charge even when several marks have the same normalized reading. -/
theorem moving_rate (rt : PacketRates) (z : a.Y) {X : ℝ} (hx : 1 ≤ X)
    (R : Airy qbar)
    (major : ∀ x j z', (a.b x).wire j z' = z → ∀ v : Emb qbar,
      z' ∉ ((a.p x).moving.r j).zeroSlots v.base → ((a.p x).moving.r j).v.s v ≤ R v)
    (rate : rt.Covers k ((Emb.mean qbar R.val + 1) / X)) :
    rt.Covers k ((a.pointCharge.slope z + 1) / X) := by
  have slope : a.pointCharge.slope z ≤ Emb.mean qbar R.val :=
    Moving.chartBudget_marks (fun x => (a.p x).moving) η a.b a.φ n i a.depth z R major
  obtain ⟨l, hl⟩ := rate
  exact ⟨l, (div_le_div_of_nonneg_right (add_le_add slope le_rfl) (zero_le_one.trans hx)).trans hl⟩

end BeltRows
end SeedEstimates.ArchSlice
end
end SectionConjecture.LogBound
