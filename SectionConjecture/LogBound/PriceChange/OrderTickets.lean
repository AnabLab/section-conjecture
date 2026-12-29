import SectionConjecture.LogBound.PriceChange.BeltDay
import SectionConjecture.LogBound.TorusLevels.CentralTicket

/-!
# The fixed instruction of a complete H reading order

Trchoice 371–425 and trmark 298–332. Only the reading changes with the
mark. The original ordered chart, budget, source and scalar data are shared.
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

attribute [local instance] beltDaySky

attribute [local instance] WindowErrors.Arch.nonzero

namespace SeedEstimates.ArchSlice

open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open ShearCalibration AnnularComparison
open Schanuel.ThermalPrice PriceChange PriceBounds
open scoped Grid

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
    (units₀ : a.A → Air a.Y a.L (M i × scalarPage s n i))
    (ρ : a.A → Equiv.Perm v.Y)


open TorusLevels.PreparedPlan.DirectCommon

variable {C₁ : ℕ} (index : Fin C₁ ≃ a.A) (he : a.depth ∘ a.ξ = s.ℓ.e) (hs : a.S ∘ a.ξ = s.ℓ.S)
    {Sd : Type} {hall : Sd → MarkedSystems.Hall} {frames : ∀ x, MarkedCharts.SeedFrames (hall x)}
    {levels : Sd → ℕ}

set_option maxHeartbeats 400000 in
/-- Register every mark of the physical order with its own chart and
tips. Both programs at that mark come from this belt. -/
def registeredOrder
    (record : ∀ l, OccurrenceTicket.Fixed frames levels (a.dayEntry units₀ ρ index l)) :
    HOrder frames levels (a.dayOrder units₀ ρ index he hs) where
  source := entryPrograms v s
  row l := a.p (index l)
  programs _ := rfl
  ticket l := (record l).1
  tips l := (record l).2.1
  fixed l := (record l).2.2

end BeltRows
end SeedEstimates.ArchSlice
end
end SectionConjecture.LogBound
