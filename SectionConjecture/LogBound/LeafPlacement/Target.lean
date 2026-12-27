import SectionConjecture.LogBound.LeafPlacement.Meal

/-!
# The exact moving target on the sampled chart

Proof-NativePanel §4. The private translation and winding come from
the realized seed. Every shot in a leaf has the very same phase,
and the replica index is the one in the cast.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LeafPlacement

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

variable [Digit] [OriginalSpaceLaws] {k ε : ℝ} {c : GateScale k}
    [c.fuel.Policy] [Fact (FlagTests.FlagTemplateLaws c.fuel.C)]
    {I : c.fuel.SynchronizedShift c.fuel.A} {M : ℕ → Reg ℕ}
    {w : Regime} {s : Seeds I M w ε} {b : (fest I M).Cast} {P n : ℕ}
    (r : s.Realized b P n) {W : Rope Unit Unit} (h : layout s.d.meal = W)
    (z : UnitAddTorus (Fin n))


/-- One page action for every tag at a fixed rotation. -/
def page (u : Circle) : ((fest I M).K b.n).GateEvaluation s.P (ArithmeticPlans.Action c.fuel.C) :=
  act s.ℓ s.σ s.g I (angles r.u r.j (z, u)) b.n

/-- The ideal point before the moving gates. -/
def start (i : Slot W) : r.v.s.P r.v.X :=
  r.put (AuxiliaryCompletion.put c.fuel.Bin (before ((fest I M).K b.n) c.fuel.C (atSlot s.d.meal h i)))

/-- Each ideal leaf uses exactly one page, also at tensor nodes. -/
def ideal (i : Slot W) (u : Circle) : r.v.s.P r.v.X :=
  let a := atSlot s.d.meal h i
  r.put (AuxiliaryCompletion.put c.fuel.Bin
    ((motion ((fest I M).K b.n) (page r z u) a).act c.fuel.C (before ((fest I M).K b.n) c.fuel.C a)))

/-- The ideal leaves recombine to the installed moving seed at every angle. -/
theorem target (u : Circle) :
    (tree W).value (fun i => ideal r h z i u) = r.v.f z u := by
  rw [r.moves (z, u), Aface_eq]
  exact install s.d.meal ((fest I M).K b.n) (page r z u) h (r.put ∘ AuxiliaryCompletion.put c.fuel.Bin)
    (r.bills.iso.comp (AuxiliaryCompletion.isometry_put c.fuel.Bin))

end
end SectionConjecture.LogBound.LeafPlacement
