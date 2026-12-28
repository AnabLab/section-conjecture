import SectionConjecture.LogBound.PriceChange.PhysicalPrep
import SectionConjecture.LogBound.PriceChange.PortSets
import SectionConjecture.LogBound.ArchOutput.IssuedWindow
import SectionConjecture.LogBound.OperandSheets.Banks

/-!
# The actual bank of the compiled operand

Trwindow 209–221, trmean 190–222. Keep one unstruck window
for the two orders and both signs.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange

noncomputable section

open Filter OAI.Analysis.Harmonic
open OAI.NumberTheory.Transcendence PeriodBounds VolumeComparison Puiseux
open Schanuel Presentation Circuit CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost Construction JointPlan Flags
open HodgeBounds.DiagramBounds ProductDisks BoundaryCosts HodgeBounds
open ArchProducts FinitePanels PassiveWindows Schanuel.Pairing
open FullRows PlacementMean OperandLetters OperandSheets
open scoped Classical

local instance physicalWindowSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

open ArchOutput PriceRows SignedSamples RowLaws InternalSheets

namespace Columns.Charts

open LeafLinks LeafPlacement LeafTemplates BoundaryCosts.Physical
open scoped Alphabet

variable {P d : ℕ} [NeZero P] {w : Regime} {k : ℝ} {c : ProductDisks.Chart w k P d}
    {p : Factors c} {z : UnitAddTorus (Fin d)} {R : Type} {m m' : Menu} {q : ℕ}
    {j : Columns p z m m' R q} {t C ζ : ℝ} {r : R → List ℝ}
    {fit : Fits (Sum.elim (pairSites k m m') r) t}
    {F : SignalTerms.Tree R} {hc : 0 < C} {K : ℝ} {hz : 0 < ζ}
    (v : Charts j fit F hc K hz) {S : ℝ} (hS : 0 < S) (i : c.ι)

local notation "B₀" => pairDesign fit F q hc K hz

variable {J L : Type} [Fintype J] [Field L] [NumberField L]
    (pp : Fin P)
    (u : (pairDesign fit F q hc K hz).I → (Block ((v.code hS).bank i).W.gen.portLayout J L)ˣ)
    (H : Bool → (Block ((v.code hS).bank i).W.gen.portLayout J L)ˣ)

/-- Read the two cut sets on the original belt. All addresses in this
window use the same preparation and the same last pair of gates. -/
def physicalWindow : OperandSheets.Window (B₀) ((v.code hS).bank i) J L :=
  onSource (A := (v.code hS).bank i) (P := P) (m := c.w.m) (X := j.register.toReg) (i := i)
    (v.leg hS i) pp (v.placement hS i u) H

/-- The internal copy has the same preparation and both last gates
equal to the identity. -/
theorem physicalWindow_internal :
    (v.physicalWindow hS i pp u H).internal =
      v.physicalWindow hS i pp u (fun _ => 1) := rfl

theorem physical_clip : (v.code hS).V (B₀).pair.o = idG :=
  rfl

theorem physical_sealed (dir : Bool) :
    ((B₀).pair.term S dir).Sealed (B₀).pair.o ((v.code hS).r dir) :=
  (B₀).pair.sealed hS dir

end Columns.Charts

end
end SectionConjecture.LogBound.PriceChange
