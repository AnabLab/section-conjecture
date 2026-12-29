import SectionConjecture.LogBound.PriceChange.PhysicalWindow
import SectionConjecture.LogBound.ArchOutput.Terminal

/-!
# The four signed readings on a physical chart

Trmean 190–222. Only the raw motions are read by hand.
The preparation, port numbering and fills all come from the chart.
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

local instance issuedChartSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

open ArchOutput PriceRows SignedSamples RowLaws InternalSheets CostedLists

attribute [local instance] MarkedRows.fintype MarkedRows.field MarkedRows.number
attribute [local instance] GateBlock.fintype GateBlock.field GateBlock.number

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

variable {κ : ℝ} {hk : 2 ≤ κ} {b l n : ℕ} {ρ : Type} {P₀ : Parameters}
    (x : PriceRows.Arch P₀ b ρ) (pp : Fin P) (T : Bool → j.register ⇝ j.register)
    (a : Fin n) {M δ y : ℝ} {E : Envelope} {N : ℕ}
    (g : GateBlock.AtPrice hk b l n (P₀.ordinary + P₀.privateDim)
      (M + δ / (units hk b l).R) E N)
    (p₀ : ℕ) [Fact p₀.Prime] (hδ : 0 < δ) (C₁ C₂ : ℝ) (hy : |y| ≤ M)
    (u : (pairDesign fit F q hc K hz).I →
      (Block ((v.code hS).bank i).W.gen.portLayout g.block.L g.block.K)ˣ)
    (H : Bool → (Block ((v.code hS).bank i).W.gen.portLayout g.block.L g.block.K)ˣ)

local notation "F₀" => gridRows (c := P₀) g p₀ hδ C₁ C₂ hy true
local notation "R₀" => gridRows (c := P₀) g p₀ hδ C₁ C₂ hy false
local notation "port₀" => issuedPort (F₀) x
local notation "A₀" => roundedCode (code v hS) (physical_sealed v hS false)
  (physical_sealed v hS true) (physical_clip v hS) p₀ δ
local notation "rel₀" => Columns.Charts.leg v hS i
local notation "DFT₀" => (dftGate (fun i => P * c.w.m i) ⨷ idG :
  beltP P c.w.m ◇ j.X ⇝ beltP P c.w.m ◇ j.X)
local notation "U₀" => (fun l => invG DFT₀ ⨟ j.motion l ⨟ DFT₀)
local notation "sheet₀" => OperandSheets.Window.sheet (physicalWindow v hS i pp u H) S false
local notation "placement₀" => Columns.Charts.placement v hS i u
local notation "strike₀" => (signal κ l * y)

set_option maxHeartbeats 400000 in
/-- The four readings of the issued terms at the actual port. It
suffices to read the unprepared motion at every pair of input slots
and the two last gates. -/
theorem physical_windows
    (hrow : g.block.rows a = (sheet₀).data)
    (hbell : c.F.W.bell i = ⟨(units hk b l).lam, (palette (F₀) x).1.2, .east⟩)
    (hu : ∀ o, AbsoluteGate (port₀).σ (port₀).z (u o) ∧
      (invG assocG ⨟ (U₀ o ⨷ idG) ⨟ assocG : beltP P c.w.m ◇ j.register ⇝ _).mat i =
        ((port₀).evalM (u o).val).submatrix (rel₀) (rel₀))
    (hlast : ∀ d, LastAt (W := c.F.W) (X := j.register) (k := i) (n := P * c.w.m i)
      (port₀) (rel₀) (T d) (H d)) :
    (Nonempty (MinusWindow (A₀) pp (strike₀) i (((F₀).source P₀ false).values x a)) ∧
      Nonempty (PlusWindow (A₀) pp T (strike₀) i (((F₀).source P₀ true).values x a))) ∧
    (Nonempty (MinusWindow (Reverse.flipComplex (A₀)) pp (strike₀) i
        (((R₀).source P₀ false).values x a)) ∧
      Nonempty (PlusWindow (Reverse.flipComplex (A₀)) pp (fun d => T (!d)) (strike₀) i
        (((R₀).source P₀ true).values x a))) := by
  obtain ⟨hW, hG, hG', hV, -⟩ := v.placement_eval hS i u (port₀) hu
  exact directed_windows x (v.code hS) pp i T a (rel₀) (placement₀).ref
    g p₀ hδ C₁ C₂ hy (placement₀).point H (v.physical_sealed hS false)
    (v.physical_sealed hS true) (v.physical_clip hS) hrow hbell hW ⟨hG, hG', hV⟩ hlast

end Columns.Charts

end
end SectionConjecture.LogBound.PriceChange
