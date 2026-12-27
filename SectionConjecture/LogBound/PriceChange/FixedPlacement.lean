import SectionConjecture.LogBound.PriceChange.FixedCharts
import SectionConjecture.LogBound.PriceChange.FixedPorts

/-!
# Preparation in the ports of the compiled chart

Trmean 53–88. The only identification needed to read a preparation
on a compiled bank is its port order. The actual motion can be
supplied separately at the arithmetic row.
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

local instance fixedPlacementSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

open LeafLinks HodgeBounds LeafPlacement LeafTemplates

open BoundaryCosts.Physical

variable {P d : ℕ} [NeZero P] {w : Regime} {k : ℝ} {c : ProductDisks.Chart w k P d}
    {p : Factors c} {z : UnitAddTorus (Fin d)} {R : Type} {m m' : Menu} {q : ℕ}

namespace Columns

variable (j : Columns p z m m' R q)
    {t C ζ : ℝ} {r : R → List ℝ} (fit : Fits (Sum.elim (pairSites k m m') r) t)
    (F : SignalTerms.Tree R) (hc : 0 < C) (K : ℝ) (hz : 0 < ζ)

variable (digits : ∀ l : (Slot (LeafPlacement.layout m) × Slot (LeafPlacement.layout m')) ⊕ R,
      FixedDigits j.X.toReg ((Sum.elim (pairSites k m m') r l).length))
    (L : FlagTests.FlagTemplateLaws c.F.C)
    {p' : ∀ i, ThermalPrice.Thermal (c.F.W.t i)}
    (L' : FlagTests.FlagTemplateLaws (.arch c.F.b c.F.s p'))
    (G : GHZ.System (modify c.F.W p'))
    (hs : c.F.b.step = c.F.b.eps)
    (he : ∀ᶠ i in c.F.W.U, c.F.W.price i = p' i)
    (hw : j.X.Warm)

variable (hp : ∀ l : (Slot (LeafPlacement.layout m) × Slot (LeafPlacement.layout m')) ⊕ R,
      Sum.elim j.point j.target l =
      ((digits l).point c.F.C (Sum.elim (pairSites k m m') r l).get).toCell)
    {S : ℝ} (hS : 0 < S) (i : c.ι)

open FullRows PlacementMean OperandLetters OperandSheets

local notation "chart₀" => fixedCharts j fit F hc K hz digits L L' G hs he hw hp
local notation "B₀" => pairDesign fit F q hc K hz

/-- The permutation on a letter is the arithmetic one on the
prescribed digits, transported to the leg of the compiled bank. -/
theorem fixed_prep {J E : Type} [Fintype J] [Field E] [NumberField E]
    (u : (B₀).I → (Block (((chart₀).code hS).bank i).W.gen.portLayout J E)ˣ)
    (l : (B₀).I ⊕ (B₀).J) (a : Slot q × List Bool) :
    ((chart₀).placement hS i u).prep l a =
      FixedPorts.prep j.X.toReg P c.w.m (B₀) (fun l => (digits l).padded)
        (fun l => (digits l).config hw.dyadic) (fun l => (digits l).order) i
        ((FixedPorts.thermalOrder j.X.toReg P c.w.m c.F.W.thermalScale q i).trans
          ((chart₀).leg hS i)) (letter (l, some a)) :=
  FixedPorts.physicalPrep_transport (c := c) j.X.toReg (B₀)
    (fun l => (digits l).padded) (fun l => (digits l).config hw.dyadic)
    (fun l => (digits l).order) i ((chart₀).leg hS i) (letter (l, some a))

end Columns
end
end SectionConjecture.LogBound.PriceChange
