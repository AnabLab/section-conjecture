import SectionConjecture.LogBound.FinitePanels.Stage

/-!
# Joint finite registers and the scalar error

Section 21 and Appendix A (`eq:realucal`). The moving and
scalar parts of the arithmetic program can be approximated on
separate auxiliary registers. Use the triangle inequality of
erratum A-3. The final scalar transport has to be checked only
on the geometric target.
-/

namespace SectionConjecture.LogBound.FinitePanels

noncomputable section
open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit ShiftedLattice CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost
open Construction JointPlan Flags ProductDisks

local instance : InterpolationSystem := recovery.sky

variable {P d n : ℕ} {r : Regime} {k : ℝ}

variable (v : ProductDisks.Chart r k P d)

/-- Finite representatives on disjoint registers. The two
geometric targets are fixed before making the last transports. -/
structure Factors where
  t : v.s.Tray
  q : v.v.Tray
  x : Hall v.F.C (v.w.Belt v.F ◇ v.X ◇ t.reg)
  y : Hall v.F.C (v.X ◇ t.reg)
  a : Hall v.F.C (v.Y ◇ q.reg)
  b : Hall v.F.C (v.Y ◇ q.reg)

namespace Factors

variable {v} (p : Factors v)

/-- The actual joint finite program. -/
def program : Stage v.panel where
  t := v.join.tray p.t p.q
  x := joined v.w v.join p.t p.q p.x p.a
  y := centre v.join p.t p.q p.y p.b

/-- Pay for the two approximations of each input separately.
No centering or exact squared product law is used. -/
theorem cost (z : UnitAddTorus (Fin d)) :
    p.program.cost z ≤
      (dist (v.s.bends p.t p.x) (v.A z) + dist (v.v.place p.q p.a) (v.scalar z)) +
      (dist v.target (v.s.place p.t p.y) + dist v.split (v.v.place p.q p.b)) := by
  change dist (v.u.bends _ (joined v.w v.join p.t p.q p.x p.a))
      (v.join.attach (v.A z) (v.scalar z)) +
    dist (v.join.tensor v.target v.split)
      (v.u.place _ (centre v.join p.t p.q p.y p.b)) ≤ _
  rw [joined, centre, ← v.join.attach_bends, ← v.join.tensor_place]
  refine add_le_add ?_ (addCost _ _ _ _ _)
  refine (dist_triangle _ (v.join.attach (v.A z) (v.v.place p.q p.a)) _).trans ?_
  rw [(v.join.iso_attach_right _).dist_eq, (v.join.iso_attach_left _).dist_eq]

/-- Alternative scalar endpoint on the same marking, with
the moving part fixed. -/
def reference (b : Hall v.F.C (v.Y ◇ p.q.reg)) : p.program.cell :=
  goal v.w (v.join.tray p.t p.q) (centre v.join p.t p.q p.y b)

/-- Restoring the scalar transports changes the geometric target
by exactly the scalar error even after copying it to the rack. -/
theorem scalar (b : Hall v.F.C (v.Y ◇ p.q.reg)) :
    dist p.program.reference (p.reference b) = dist p.b b := by
  let t := v.join.tray p.t p.q
  let f := fun b => centre (Y := v.Y) v.join p.t p.q p.y b
  have h (c d : Hall v.F.C (v.Y ◇ p.q.reg)) :
      dist (v.u.copies (v.w.Rack v.F) (v.u.place t (f c)))
        (v.u.copies (v.w.Rack v.F) (v.u.place t (f d))) =
        dist (goal v.w t (f c)) (goal v.w t (f d)) := by
    rw [copies_place, copies_place, (iso_bends t).dist_eq]
    exact (Zone.isometry_toCell.dist_eq _ _).symm
  refine (h p.b b).symm.trans ?_
  rw [(v.u.iso_copies _).dist_eq]
  unfold f t centre
  rw [← v.join.tensor_place, ← v.join.tensor_place]
  unfold Couple.tensor
  rw [((table ..).iso_tensor_left _ _).dist_eq]
  exact (Whole.iso_place v.F.C v.c.l p.q).dist_eq _ _

end Factors

end
end SectionConjecture.LogBound.FinitePanels
