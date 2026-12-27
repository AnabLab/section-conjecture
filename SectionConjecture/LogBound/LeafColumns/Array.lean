import SectionConjecture.LogBound.LeafColumns.Source
import SectionConjecture.LogBound.LeafColumns.Belt

/-!
# Tree samples from all physical columns

Trwindow 209–221 and S10 of #2098. The finite operand is the
geodesic expression of the actual belt gates at the padded inputs.
All its leaf spools and all their placed columns are then exact.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LeafColumns

noncomputable section

open Filter Topology OAI.Analysis.Harmonic
open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit ShiftedLattice CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost
open Construction JointPlan Flags Flags.PhaseTests
open VolumeComparison HodgeBounds.DiagramBounds
open ProductDisks BoundaryCosts
open HodgeBounds
open scoped Alphabet

local instance : InterpolationSystem := recovery.sky
open FinitePanels

variable {k : ℝ} {w : Regime} {P d : ℕ} {c : ProductDisks.Chart w k P d}
    {L : Type} (s : L → Source c.F c.X) (θ : Circle → Spin) (z : UnitAddTorus (Fin d))

/-- The actual sampled array before applying the last gates. -/
def array (E : SignalTerms.Tree L) (t : c.s.Tray) :
    Hall c.F.C (c.w.Belt c.F ◇ c.X ◇ t.reg) :=
  E.value fun l => run (((s l).tracks.tensor (Tracks.identity c.F t.reg)).belt c.w.all
    (fun i j => θ (c.α z * c.τ i * Window.sample j)))
    (hallO c.F.C (c.w.Belt c.F) ⊠ ((s l).x ⊠ hallO c.F.C t.reg))

/-- Continuous angle function of one leaf, in the placed stock. -/
def phase (t : c.s.Tray) (l : L) (u : Circle) : c.s.P c.X :=
  c.s.place t (run (column (s l).tracks t (fun _ => θ u)) ((s l).x ⊠ hallO c.F.C t.reg))

/-- Directly supply the moving tree witness from the rotation map
and the choice of the finite operand, with no column hypotheses. -/
def samples (E : SignalTerms.Tree L) (b : Factors c) (hθ : Continuous θ)
    (hx : b.x = array (c := c) s θ z E b.t) :
    b.TreeSamples z E (phase (c := c) s θ b.t) :=
  Factors.TreeSamples.of_gates
    (fun l => (s l).x ⊠ hallO c.F.C b.t.reg)
    (fun l j => column (s l).tracks b.t (fun i => θ (c.α z * c.τ i * Window.sample (j i))))
    (fun l => ((s l).tracks.tensor (Tracks.identity c.F b.t.reg)).belt c.w.all
      (fun i j => θ (c.α z * c.τ i * Window.sample j)))
    (fun l i j => (column (s l).tracks b.t (fun _ => θ (c.α z * c.τ i * Window.sample j))).mat i)
    (fun _ _ _ => rfl) (fun _ _ => rfl) hx
    (fun l => continuous (s l).tracks b.t (s l).x (s l).fluid hθ)
    (fun l => placed (s l).tracks b.t (s l).x (s l).fluid hθ c.w.all (fun i j => c.α z * c.τ i * Window.sample j))

end
end SectionConjecture.LogBound.LeafColumns
