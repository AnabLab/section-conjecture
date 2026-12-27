import SectionConjecture.LogBound.PriceChange.PairFull
import SectionConjecture.LogBound.PriceChange.Control
import SectionConjecture.LogBound.PriceChange.PairDesign

/-!
# Terms for two sampled preparations

Trmean 53–88 and trwindow 209–221. Keep the scalar page active in
the instruction. The placement is independent of frequency.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange

noncomputable section

open Filter OAI.Analysis.Harmonic
open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost Construction JointPlan Flags
open VolumeComparison HodgeBounds.DiagramBounds
open ProductDisks BoundaryCosts HodgeBounds
open ArchProducts FinitePanels PassiveWindows Schanuel.Pairing
open scoped Alphabet Classical

local instance markedSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

open LeafLinks HodgeBounds LeafPlacement LeafTemplates

variable {P d : ℕ} [NeZero P] {w : Regime} {k : ℝ} {c : ProductDisks.Chart w k P d}
    {p : Factors c} {z : UnitAddTorus (Fin d)}
    {R : Type} {t C ζ : ℝ} {m m' : Menu} {r : R → List ℝ}
    (fit : Fits (Sum.elim (pairSites k m m') r) t)
    (F : SignalTerms.Tree R) (q : ℕ) (hc : 0 < C) (K : ℝ) (hz : 0 < ζ)
    (s : Slot (LeafPlacement.layout m) → LeafColumns.Source c.F c.X) (θ : Circle → Spin)
    (hp : p.x = LeafColumns.array (c := c) s θ z (tree (LeafPlacement.layout m)) p.t)
    {Q Y H : ThermalReg c.F.W.thermalScale} (b : Y ◇ H ⇝ (c.Y ◇ p.q.reg).post)
    (hd : p.t.reg.post = ampR (c.X.post ◇ Y) q ◇ Q)
    (h : Slot (LeafPlacement.layout m') → Y ⇝ Y) (a : Slot (LeafPlacement.layout m') → Cell c.F.W Y)
    (ha : p.a.toCell = run b (((tree (LeafPlacement.layout m')).value fun i => run (h i) (a i)) ⊠
      cellO c.F.W H))

local notation "X₁" => (c.X.post ◇ Y)
local notation "B₁" => pairDesign fit F q hc K hz
local notation "order₁" => pairLayout (W := c.F.W) (X := c.X.post) (Y := Y)
  (H := H) hd (trays (A := c.X) (R := c.Y) c.join p.t p.q) b
local notation "spare" => cellO c.F.W Q ⊠ cellO c.F.W H
/-- Each measured rotation uses the same scalar gate at all frequencies. -/
def pairedGates (z : UnitAddTorus (Fin d))
    (l : Slot (LeafPlacement.layout m) × Slot (LeafPlacement.layout m')) :
    beltP P c.w.m ◇ X₁ ⇝ beltP P c.w.m ◇ X₁ :=
  pairedGate (LeafLinks.sampled c (s l.1) θ z) (h l.2)

/-- The actual pre-gate inputs of the two preparations. -/
def pairedStates (l : Slot (LeafPlacement.layout m) × Slot (LeafPlacement.layout m')) :
    Cell c.F.W X₁ :=
  (s l.1).x.toCell ⊠ a l.2

local notation "g₁" => (pairedGates (c := c) s θ h z)
local notation "x₁" => (pairedStates (c := c) s a)

include hp ha in
/-- The product design uses exactly the two issued geodesic trees,
in their original order, before any placement approximation. -/
theorem paired_array :
    transfer (width c) p.program.x.toCell =
      augment (order₁) (spare) (array (c := c) (B₁) g₁ x₁) :=
  pair_columns s θ hp b hd (tree (LeafPlacement.layout m')) h a ha

/-- Use the two actual finite factors in the issued pair. The code and
the final transports can be chosen after the two samples are fixed. -/
def pairedTerms {S : ℝ} (y : R → Cell c.F.W X₁)
    (A : ScanReading.Compiled c.F.W (beltP P c.w.m ◇ X₁ ◇ ampR X₁ q)
      ((B₁).pair.term S false) ((B₁).pair.term S true))
    (T : Bool → X₁ ◇ ampR X₁ q ⇝ X₁ ◇ ampR X₁ q)
    (U : X₁ ◇ ampR X₁ q ⇝ X₁ ◇ ampR X₁ q) :
    Terms ((B₁).pair.term S false) ((B₁).pair.term S true) p :=
  physicalTerms (p := p) (B₁) g₁ x₁ y (order₁) (spare)
    (paired_array fit F q hc K hz s θ hp b hd h a ha) A T U

end
end SectionConjecture.LogBound.PriceChange
