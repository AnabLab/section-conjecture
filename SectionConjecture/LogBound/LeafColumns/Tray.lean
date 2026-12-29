import SectionConjecture.LogBound.LeafColumns.Diagonal

/-!
# Installing all columns on the same tray

Trwindow 209–221. Before taking the cloud limit, evaluate each
column at its own sequence of phases, with the identity acting on
the tray. At every page this gives the constant-phase gate of that
page, including the exceptional indices.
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
open LeafPlacement LeafGates

variable {ι : Type} {F : Pod ι} {r : Pitch F} {s : r.Stock} {X : Safe F.C.mood}
    {f : (ι → Spin) → Mov X X} (h : Tracks F f) (t : s.Tray)

/-- The physical gate for one sequence of phases. -/
def column (u : ι → Spin) : X ◇ t.reg ⇝ X ◇ t.reg :=
  (h.tensor (Tracks.identity F t.reg)).gate u

/-- Every matrix of the column is a sample of the one-phase gate. -/
theorem column_mat (u : ι → Spin) (i : ι) :
    (column h t u).mat i = (column h t (fun _ => u i)).mat i := rfl

theorem column_back (u : ι → Spin) (i : ι) :
    (column h t u).back i = (column h t (fun _ => u i)).back i := rfl

/-- The constant-phase gate agrees with the actual leaf motion, tensored
with the tray identity, at every page. -/
theorem column_agrees (θ : Spin) :
    Agrees t (column h t (fun _ => θ)) (f fun _ => θ) :=
  Filter.Eventually.of_forall fun _ => rfl

/-- Placing the gated column at the exact input. -/
theorem column_place (u : ι → Spin) (x : Hall F.C X) :
    s.place t (run (column h t u) (x ⊠ hallO F.C t.reg)) =
      Whole.solo F.C r.l s.I ((f u).act F.C x) := by
  rw [column, Tracks.run_gate, Mov.act_par, Mov.act_ident]
  exact Whole.place_pack_o F.C r.l t _

end
end SectionConjecture.LogBound.LeafColumns
