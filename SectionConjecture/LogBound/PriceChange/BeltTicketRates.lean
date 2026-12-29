import SectionConjecture.LogBound.PriceChange.BeltAxisRates
import SectionConjecture.LogBound.TraceCharts.TicketAxis

/-!
# The registered rate on the actual ticket readings

Trchoice 89–104. Transfer the estimate for the translated readings through
the same dependent pair equality used by the comparison of the two lists.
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

local instance readingsSky : InterpolationSystem := recovery.sky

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

/-- The price holds on any belt reading the prescribed tickets, including
at the reserved time position with the unit height. -/
theorem moving_of_readings (rt : PacketRates) (z : a.Y) {X : ℝ} (hx : 1 ≤ X)
    (pay : Airy qbar)
    (read : a.A → Σ p : HRead v, p.moving.Chart a.Y)
    (issued : ∀ x, (⟨a.p x, a.b x⟩ : Σ p : HRead v, p.moving.Chart a.Y) = read x)
    (major : ∀ x, SeedLines.AxisBound v z pay (read x))
    (rate : rt.Covers k ((Emb.mean qbar pay.val + 1) / X)) :
    rt.Covers k ((a.pointCharge.slope z + 1) / X) := by
  refine a.moving_rate rt z hx pay ?_ rate
  intro x
  have bound := major x
  rw [← issued x] at bound
  exact bound

end BeltRows
end SeedEstimates.ArchSlice
end
end SectionConjecture.LogBound
