import SectionConjecture.LogBound.PriceChange.Columns

/-!
# Issued terms on the chosen digit charts

Trmean 53–88. Keep the coordinates, shears and supported comparison
for the two operands together. The same letters occur in the
complex evaluation and in the arithmetic bank.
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

local instance chartSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

open LeafLinks HodgeBounds LeafPlacement LeafTemplates

open BoundaryCosts.Physical

variable {P d : ℕ} [NeZero P] {w : Regime} {k : ℝ} {c : ProductDisks.Chart w k P d}
    {p : Factors c} {z : UnitAddTorus (Fin d)} {R : Type} {m m' : Menu} {q : ℕ}

namespace Columns

variable (j : Columns p z m m' R q)
    {t C ζ : ℝ} {r : R → List ℝ} (fit : Fits (Sum.elim (pairSites k m m') r) t)
    (F : SignalTerms.Tree R) (hc : 0 < C) (K : ℝ) (hz : 0 < ζ)

local notation "B₀" => pairDesign fit F q hc K hz

/-- The array fixes a gate and an input at each pair of leaves. -/
def motion := pairedGates (c := c) j.src j.θ j.scalarGate z

def point := pairedStates (c := c) j.src j.scalarInput

/-- One choice of the digit coordinates on the actual board for every
letter in this marking. The supported prices occur only in the point
comparison. In particular every gate still acts on the original board. -/
structure Charts where
  price : ∀ i, ThermalPrice.Thermal (c.F.W.t i)
  agree : ∀ᶠ i in c.F.W.U, c.F.W.price i = price i
  system : GHZ.System (modify c.F.W price)
  warm : j.X.Warm
  D : ∀ l, Fin ((B₀).g l) → ThermalReg c.F.W.thermalScale
  cf : ∀ l i u, GHZ.Config (D l i u)
  π : ∀ l u, j.X u ≃ ∀ i, D l i u
  active : ∀ l i, (D l i).Warm
  input : ∀ l, cell agree (Sum.elim j.point j.target l) =
    run (MatrixIso.perm (X := row (D l)) (Y := j.X) fun u => (π l u).symm)
      (templates system (D l) fun i => ((B₀).θ l i : ℝ) * t)

namespace Charts

variable {j fit F hc K hz} (v : Charts j fit F hc K hz)
    {S : ℝ} (hS : 0 < S) (T : Bool → j.register ⇝ j.register) (U : j.register ⇝ j.register)

/-- The precise letter gates required by the bank. -/
def letters := physicalCopies (c := c) (B₀) j.motion v.D v.cf v.π

/-- Compile at the positive scale of the source. -/
def code := physicalCode (c := c) (B₀) j.motion v.agree v.system v.warm v.D v.cf v.π t hS

/-- The pair of physical terms at the chosen final gates. -/
def issue : Terms ((B₀).pair.term S false) ((B₀).pair.term S true) p :=
  j.terms fit F hc K hz (v.code hS) T U

set_option maxHeartbeats 400000 in
/-- Use this board's digit estimates, for either order of the pair. -/
theorem control (ht : j.X.rate * t ^ 2 ≤ (S * C) ^ 2)
    (hv : ∀ i, ArchDecay.Within (v.letters i) (S * K))
    {β : ℝ} (hβ : ζ + C / √(2 ^ q) ≤ β) :
    controlled (B₀) S β (v.issue hS T U) := by
  have h := paired_control fit F q hc K hz j.src j.θ j.sampled (scalarOrder c.Y.post j.e)
    j.copies j.scalarGate j.scalarInput j.stationary j.target v.agree v.system v.warm
    v.D v.cf v.π hS v.active ht v.input hv T U hβ
  exact h

end Charts
end Columns

end
end SectionConjecture.LogBound.PriceChange
