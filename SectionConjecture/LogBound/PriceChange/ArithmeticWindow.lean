import SectionConjecture.LogBound.PriceChange.ArithmeticMoving
import SectionConjecture.LogBound.PriceChange.ArithmeticScalar
import SectionConjecture.LogBound.PriceChange.FixedPair
import SectionConjecture.LogBound.PriceChange.DigitLayout

/-!
# The arithmetic row of two fixed programs

Trwindow 209–221, trmean 53–88 and Proof-PrescribedRows §§1–4.
Index the programs, terminal unit, belt and all digit positions at
the prescribed replica and day. Neither the sample nor the cases
of successful selection occur in this row.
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

local instance fixedRowSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

namespace SeedEstimates.ArchSlice

open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Schanuel.ThermalPrice PriceChange PriceBounds
open scoped Grid

attribute [local instance] mask_full Sampling.full

variable {B : Type} [Fintype B] {ι : B → Type} [∀ z, Finite (ι z)]
    {k J ε η' : ℝ} (v : Moving ι k J ε) (η : ℝ) (s : Program k η' J ε) (n : ℕ)

abbrev Moving.page := (counter k (melodies k η) n).table (v.Y × v.prep.W) v.prep.pile

abbrev scalarPage := (counter k (melodies k η') n).table (s.Y × s.prep.W) s.prep.pile

variable (M : Reg ℕ) (P : ℕ) [NeZero P] (d : ℕ → ℕ) [∀ i, NeZero (d i)]
    {R : Type} {m m' : Menu} (hm : v.prep.meal.menu = m) (hm' : s.prep.meal.menu = m')
    {t C ζ : ℝ} {r : R → List ℝ} (fit : Fits (Sum.elim (pairSites k m m') r) t)
    (F : SignalTerms.Tree R) (q : ℕ) (hc : 0 < C) (K : ℝ) (hz : 0 < ζ)
    (A : DigitLayout (v.page η n) M (scalarPage s n) (pairSites k m m') r)
    (hw : ((v.page η n).prod (M.prod (scalarPage s n))).Dyadic)
    (i : ℕ) (pp : Fin P) (pace : ℝ)
    {Y L : Type} [Fintype Y] [Field L] [NumberField L]
    (b : v.Chart Y) (ξ : Bool ↪ Y) (φ : L →+* qbar)
    (u : Air Y L (M i × scalarPage s n i))

/-- Evaluate the two preassigned lists of slots and descend both
units at the exact number of windows and the given pace. -/
def arithmeticRow : FixedPorts.Packed (pairDesign fit F q hc K hz) Y L :=
  FixedPorts.paired (v.page η n) M (scalarPage s n) P d (pairDesign fit F q hc K hz)
    (fun l => (A.digits l).padded) (fun l => (A.digits l).config hw)
    (fun l => (A.digits l).order) i pp t pace (b.axis true) (b.axis false)
    (RingHom.id qbar) s.φ (Function.Embedding.refl _) ξ φ
    (fun l => v.chartUnits η b n i hm l.1) (fun l => s.chartUnits n i hm' l.2) u

end SeedEstimates.ArchSlice
end
end SectionConjecture.LogBound
