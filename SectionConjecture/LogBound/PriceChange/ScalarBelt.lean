import SectionConjecture.LogBound.PriceChange.ScalarAtBank
import SectionConjecture.LogBound.PriceChange.BeltRates
import SectionConjecture.LogBound.PriceChange.BeltForms
import SectionConjecture.LogBound.MarkedCatalogue.DirectedBlocks
import SectionConjecture.LogBound.InternalSheets.SharedSlot
import SectionConjecture.LogBound.PriceChange.HTemplate
import SectionConjecture.LogBound.PriceChange.EndpointInputs

/-!
# A uniform scalar allowance for both H banks

Trmean 190–268. Use the bank's pole allowance at the original scalar
cutback. The same day cutoff works at every compatible embedding.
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

local instance scalarBeltSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

namespace SeedEstimates.ArchSlice

open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice ShearCalibration AnnularComparison
open Schanuel.ThermalPrice PriceChange PriceBounds
open scoped Grid

attribute [local instance] mask_full Sampling.full

open OperandSheets CostedLists PriceRows MarkedCatalogue
open OperandLetters PlacementMean RowLaws InternalSheets TraceCharts Topology
open MovingGates SignedSamples Pivot TraceRows

/-- The scalar allowance can be set to the envelope constant before
choosing the observation. Only the registered data are used. -/
theorem BeltRows.eventually_scalar {k J α η' : ℝ} (s : Program k η' J α) (hk : 2 ≤ k) :
    ∀ᶠ i in atTop,
    ∀ {B : Type} [Fintype B] {ι : B → Type} [∀ z, Finite (ι z)]
    (v : Moving ι k J α) (η : ℝ)
    (n : ℕ) (M : Reg ℕ) (P : ℕ) [NeZero P] (d : ℕ → ℕ) [∀ i, NeZero (d i)]
    {R : Type} {m m' : Menu} (hm : v.prep.meal.menu = m) (hm' : s.prep.meal.menu = m')
    {t C ζ : ℝ} {r : R → List ℝ} (fit : Fits (Sum.elim (pairSites k m m') r) t)
    (F : SignalTerms.Tree R) (q : ℕ) (hc : 0 < C) (K : ℝ) (hz : 0 < ζ)
    (D : DigitLayout (v.page η n) M (scalarPage s n) (pairSites k m m') r)
    (hw : ((v.page η n).prod (M.prod (scalarPage s n))).Dyadic)
    {c₀ : RowLaws.Parameters} {j N : ℕ} {cap δ : ℝ} {env : Envelope}
    (row : BeltRows v η s n M P d hm hm' fit F q hc K hz D hw i c₀ N hk j cap δ env)
      (τ : qbar →+* ℂ),
      row.scalarBound τ ≤ Real.exp (env.F * (units hk i j).R / (units hk i j).lam) := by
  filter_upwards [s.eventually_scalar_at_bank hk] with i h
  intro B inst ι fin v η n M P hP d hd R m m' hm hm' t C ζ r fit F q hc K hz D hw c₀ j N
    cap δ env row τ
  exact h n j row.φ τ row.depth row.ξ row.S _ env.F env.one row.paid.depth row.mesh
    (scalar_le_cutback v η s n i row.p row.b (fun _ => row.ξ) row.φ row.last row.first) row.paid.pit

end SeedEstimates.ArchSlice
end
end SectionConjecture.LogBound
