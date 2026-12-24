import SectionConjecture.LogBound.FinitePanels.Bridge

/-!
# Finite representatives for a marked panel

Section 23.8, using (21.4) and Appendix A. The tray may
depend on the marking. A single pair of finite states is
used at all the windows of a marking.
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

/-- A full program output and one target on a common finite
auxiliary register. -/
structure Stage (v : Panel P d) where
  t : v.s.Tray
  x : Hall v.F.C (v.w.Belt v.F ◇ v.X ◇ t.reg)
  y : Hall v.F.C (v.X ◇ t.reg)

namespace Stage

variable {v : Panel P d} (a : Stage v) (z : UnitAddTorus (Fin d))

/-- A window on the same finite register. -/
abbrev cell := Cell v.F.W (rackP v.w.m ◇ (v.X ◇ a.t.reg).post)

/-- The actual left operand after the Fourier step. -/
abbrev output (i : Fin P) : a.cell := present v.w a.t a.x (v.window i)

/-- The target on the rack of that window. -/
abbrev reference : a.cell := goal v.w a.t a.y

/-- Total cost of realizing the two completed states, before
the signal normalization. -/
def cost : ℝ :=
  dist (v.s.bends a.t a.x) (v.actual z) + dist v.target (v.s.place a.t a.y)

/-- The additional cost is independent of the number of windows.
The pointwise analytic bounds are the original ones on the panel. -/
theorem row :
    ∃ g : Fin P → a.cell, Flags.rms (fun i => dist (a.output i) (g i)) ≤ a.cost z ∧
      ∀ i, dist (g i) a.reference ≤
        dist (v.w.I (v.window i) (v.actual z)) (v.s.copies _ v.target) := by
  obtain ⟨g, h, e⟩ := bridge v.w a.t a.x a.y (v.actual z) v.target
  refine ⟨fun i => g (v.window i), ?_, fun i => e (v.window i)⟩
  rw [Flags.rms, v.average (fun i => dist (present v.w a.t a.x i) (g i))]
  rw [Flags.rms, meanSq, ← Finset.mul_sum, ← div_eq_inv_mul] at h
  exact h

end Stage

end
end SectionConjecture.LogBound.FinitePanels
