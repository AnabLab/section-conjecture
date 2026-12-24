import SectionConjecture.LogBound.PassiveWindows.Arch
import SectionConjecture.LogBound.PassiveWindows.Align
import SectionConjecture.LogBound.FinitePanels.Result

/-!
# One forward program for the full marked array

Section 21 (`eq:ax5`) and Appendix A. The active register is
the one used by the arithmetic program. Both operands share
a spectator, and the transfer is independent of frequency.
-/

namespace SectionConjecture.LogBound.PassiveWindows

noncomputable section
open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit ShiftedLattice CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost
open Construction JointPlan Flags ProductDisks

local instance : InterpolationSystem := recovery.sky

open Schanuel.Pairing WindowErrors FinitePanels
open scoped Classical

variable {ι α : Type} {u v : Term α} {P d n : ℕ} {r : Regime} {k : ℝ}

variable {c : ProductDisks.Chart r k P d}

/-- Number of windows in the program and on the board. -/
theorem width (c : ProductDisks.Chart r k P d) : P = c.w.P := by
  simpa using Fintype.card_congr c.window

/-- Read the same window index after relabelling the board. -/
def order (c : ProductDisks.Chart r k P d) : Equiv.Perm (Fin P) :=
  c.window.trans (finCongr (width c).symm)

variable [NeZero P]
attribute [local instance] Arch.nonzero

/-- Arithmetic program, real operands before the Fourier step,
and the common auxiliary register of the complex chart. -/
structure Terms (u v : Term α) (p : Factors c) where
  X : ThermalReg c.F.W.thermalScale
  S : ThermalReg c.F.W.thermalScale
  j : X ◇ S ⇝ ((c.X ◇ c.Y) ◇ (c.join.tray p.t p.q).reg).post
  s : Cell c.F.W S
  A : ScanReading.Compiled c.F.W (beltP P c.w.m ◇ X) u v
  T : Bool → X ⇝ X
  Q : X ⇝ X
  x : Cell c.F.W (beltP P c.w.m ◇ X)
  y : Cell c.F.W X
  full : transfer (width c) p.program.x.toCell = augment j s x

namespace Terms

variable {p : Factors c} (a : Terms u v p)

/-- The program used on every window of this marking. -/
abbrev program : Arch u v P where
  ι := c.ι
  W := c.F.W
  X := a.X
  m := c.w.m
  A := a.A
  T := a.T
  Q _ := idG ⨷ a.Q

/-- The Fourier change must precede the choice of window. -/
def moving : a.program.full := transform a.x

/-- Repeated active reference of the same program. -/
def target : a.program.full := baseline a.program a.y

/-- The actual embedding used to read the geometric calibration. -/
def inclusion (x : Cell c.F.W (rackP c.w.m ◇ a.X)) : p.program.cell :=
  place a.program a.j a.s x

/-- No inverse is needed on the geometric point. -/
theorem preserves : Isometry a.inclusion := iso a.program a.j a.s

/-- The full-array identity implies every window identity. -/
theorem moving_eq (i : Fin P) :
    a.inclusion (a.program.left a.moving (order c i)) = p.program.output i := by
  refine (actual a.program a.j a.s a.moving (order c i)).trans ?_
  refine (commutes a.j a.s (order c i) (transform a.x)).trans ?_
  exact (select (W := c.F.W) (m := c.w.m) (N := c.w.P) (width c) (c.window i)
      a.j a.s p.program.x.toCell a.x a.full).symm

/-- Read the geometric distance on the joint finite register,
after the last scalar gate, with the passive factors in place. -/
def geometric (b : Hall c.F.C (c.Y ◇ p.q.reg)) : ℝ :=
  dist (run (restore a.program a.j) (centre c.join p.t p.q p.y b).toCell)
    (run a.j (run a.Q (run (a.T true) a.y) ⊠ a.s))

/-- This geometric measurement is repeated identically at
all windows of a marking. -/
theorem geometric_eq (b : Hall c.F.C (c.Y ◇ p.q.reg)) (i : Fin P) :
    dist (p.reference b) (a.inclusion (a.program.right a.target i)) = a.geometric b := by
  have h : p.reference b =
      cellO c.F.W (rackP c.w.m) ⊠ (centre c.join p.t p.q p.y b).toCell := by
    change (hallO c.F.C (c.w.Rack c.F) ⊠ centre c.join p.t p.q p.y b).toCell = _
    rw [Zone.toCell_pack, Zone.toCell_hallO]
  rw [h]
  exact distance a.program a.j a.s a.y i a.Q rfl (centre c.join p.t p.q p.y b).toCell

end Terms

end
end SectionConjecture.LogBound.PassiveWindows
