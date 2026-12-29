import SectionConjecture.LogBound.PriceChange.HLayout
import SectionConjecture.LogBound.PriceChange.FinitePairs

/-!
# The arithmetic digits of a replayed H list

Trchoice 407–421, 425–441. The menu, selected leaf and ray are
fixed before choosing the height and mode register. The digit layout
can depend on those last two parameters. Its reference and both
operands are available at every actual reading of the moving page.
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
open scoped Alphabet Classical
local instance replayDigitsSky : InterpolationSystem := recovery.sky
namespace SeedEstimates.ArchSlice

open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice ShearCalibration AnnularComparison
open Schanuel.ThermalPrice PriceChange PriceBounds
open scoped Grid

attribute [local instance] mask_full Sampling.full

open OperandSheets CostedLists PriceRows MarkedCatalogue

variable {B : Type} [Fintype B] {ι : B → Type} [∀ z, Finite (ι z)]
    {k J α η' : ℝ} (v : Moving ι k J α) (η : ℝ) (s : Program k η' J α)

open OAI.AlgebraicGeometry.ZilberPink.Grid (ScaleCap)

variable {R : Type} {m m' : Menu} (hm : v.prep.meal.menu = m) (hm' : s.prep.meal.menu = m')
    {Z : Type} [PeriodBounds.Alphabet Z] [AddCommGroup Z] (E : Z ≃ v.Y × s.Y)
    (ray : FlagMetric.RayCharts Z) (time : ℕ) (pick : R)
    {n : ℕ} {M : Reg ℕ} {r : R → List ℝ}

/-- The stamped leaf and the two input arrays on the actual page.
The sheet can change, including the scalar embedding. -/
def ReplayDigits (F : SignalTerms.Tree R)
    (D : DigitLayout (v.page η n) M (scalarPage s n) (pairSites k m m') r) : Prop :=
  F = .leaf pick ∧
  ∀ z : HRead v,
    D.Represents (menuPair (counter k (melodies k η) n) (counter k (melodies k η') n)
      z.moving.prep.meal (z.scalar s).prep.meal hm hm') pick
      (rayReference k (pageLen Nat.succ n) (melodies k η n) (melodies k η' n)
        z.moving.prep (z.scalar s).prep E ray J time)

set_option maxHeartbeats 400000 in
/-- Only the H depth is used. The width is the one selected by the
book before the mode register and the replica were given. -/
theorem replay_digits {k₀ : ℕ} (hk : 0 < k)
    {left right : ResidueForm} (depth : ray.depth = 1)
    (hl : v.prep.anc.form = left) (hr : s.prep.anc.form = right)
    {T : ℝ} (fit : Fits (Sum.elim (pairSites 1 m m') r) T)
    (width : r pick = (PairPlan.Input.mk m m' left right).widths k₀ time J .H ())
    (n : ℕ) (M : Reg ℕ) :
    ∃ D : DigitLayout (v.page η n) M (scalarPage s n) (pairSites k m m')
        (fun i => (r i).map (k * ·)),
      ReplayDigits v η s hm hm' E ray time pick (.leaf pick) D := by
  have digits := exists_hLayout v η s n M hm hm' hk E ray time 1 depth hl hr fit pick width
  obtain ⟨D, reads⟩ := digits
  exact ⟨D, rfl, reads⟩

end SeedEstimates.ArchSlice
end
end SectionConjecture.LogBound
