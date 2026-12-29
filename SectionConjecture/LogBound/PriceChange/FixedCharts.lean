import SectionConjecture.LogBound.PriceChange.FixedRegister
import SectionConjecture.LogBound.PriceChange.Charts

/-!
# Compiling prescribed columns with fixed digit coordinates

Trmean 53–88. On each marking, check only the point identity at
the original prices. The digit registers, shear coordinates and
permutation are those prescribed before the sample.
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

local instance fixedChartSky : InterpolationSystem := recovery.sky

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

/-- The chart consumes prescribed digits in the order of the pair design.
The proof of the point comparison does not choose any coordinates. -/
def fixedCharts
    (hp : ∀ l : (Slot (LeafPlacement.layout m) × Slot (LeafPlacement.layout m')) ⊕ R,
      Sum.elim j.point j.target l =
      ((digits l).point c.F.C (Sum.elim (pairSites k m m') r l).get).toCell) :
    j.Charts fit F hc K hz where
  price := p'
  agree := he
  system := G
  warm := hw
  D l := (digits l).thermal c.F.b
  cf l := (digits l).config hw.dyadic
  π l := (digits l).order
  active l := (digits l).active hs hw
  input l := by
    have h := (digits l).read L L' G hs he hw (Sum.elim (pairSites k m m') r l).get
      (fun i => (fit.2 l i).1)
    rw [← funext (pairDesign_raw fit F q hc K hz l)] at h
    rw [hp l]
    exact h

end Columns
end
end SectionConjecture.LogBound.PriceChange
