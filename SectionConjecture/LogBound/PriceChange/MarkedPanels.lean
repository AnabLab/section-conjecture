import SectionConjecture.LogBound.PriceChange.SlicePanel
import SectionConjecture.LogBound.PriceChange.GeometricCost

/-!
# Marked source of a family of issued panels

Trmean 37–109 and trchoice 425–438. Compute prices from the
original panels and retain their order and final gates when
passing to the marked source.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange

noncomputable section

open OAI.Analysis.Harmonic
open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost Construction JointPlan Flags
open VolumeComparison HodgeBounds.DiagramBounds
open ProductDisks BoundaryCosts HodgeBounds
open ArchProducts FinitePanels PassiveWindows Schanuel.Pairing
open LeafLinks LeafPlacement LeafTemplates
open scoped Alphabet Classical

local instance markedPanelsSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

namespace Panel

open WindowErrors Volume OperandTests

attribute [local instance] Operands.lattice Operands.book Operands.metric Operands.priced

variable {w : Regime} {k β ε : ℝ} {n d q l : ℕ} {g : Grouped w k d} [NeZero g.P]
    {z : UnitAddTorus (Fin d)} {Γ R : Type} {m m' : Menu} {t C K ζ : ℝ}
    {u : R → List ℝ} {fit : Fits (Sum.elim (pairSites k m m') u) t}
    {F : SignalTerms.Tree R} {hc : 0 < C} {hz : 0 < ζ} {hs : 0 < signal k l}
    {endpoint : Fin g.m → ℝ}

/-- Forward prices in the prescribed arithmetic order, computed directly
from the issued panels with identity final isometry. -/
abbrev prices {D : Fin g.m → ℝ}
    (panel : ∀ i, Panel (g.v i) z fit F q hc K hz l hs ε (D i) (endpoint i))
    (e : Fin n ≃ Fin g.n) (hn : 0 < n) : Operands.{1} n :=
  PassiveWindows.prices (q := g) (p := fun i => (panel i).f)
    (fun i => (panel i).charts.issue hs (panel i).T idG) e hn hs

variable (X : Γ → ℝ) (lift : Fin g.m → Γ)
    (panel : ∀ i, Panel (g.v i) z fit F q hc K hz l hs ε (X (lift i)) (endpoint i))
    (e : Fin n ≃ Fin g.n) (hn : 0 < n) (hε : 0 < ε)
    (hβ : ζ + C / √(2 ^ q) ≤ β)
    (he : Flags.rms endpoint ≤ (7 * ε / 128) * signal k l)

include hε hβ he in
/-- Install the panels on all markings. The endpoint allowance and the
three pointwise allowances sum to one eighth of the tolerance. -/
def marked : MarkedSource g l z X (prices panel e hn) β ε :=
  marked_issued_endpoint X lift fit F hc K hz (p := fun i => (panel i).f)
    (fun i => (panel i).j) (fun i => (panel i).charts) hs
    (fun i => (panel i).T) (fun _ => idG)
    (fun i => (panel i).W) (fun i => (panel i).ht) (fun i => (panel i).hy)
    hε (fun i => (panel i).bounds) hβ e hn rfl
    (fun i => (panel i).target) (fun i => (panel i).split) endpoint
    (fun i => (panel i).cost) he (fun i => (panel i).reading)
    (by positivity) (by linarith only)

/-- Each marking keeps its original arithmetic program and both terms. -/
theorem marked_issue (i : Fin g.m) :
    (marked X lift panel e hn hε hβ he).a i =
      (panel i).charts.issue hs (panel i).T idG := rfl

/-- The last isometry in a marked panel is the identity. -/
theorem marked_Q (i : Fin g.m) :
    ((marked X lift panel e hn hε hβ he).a i).Q = idG := rfl

end Panel

end
end SectionConjecture.LogBound.PriceChange
