import SectionConjecture.LogBound.ProductDisks.Markings
import SectionConjecture.LogBound.ProductDisks.Lines

/-!
# The pre-rotation list on one arithmetic replica

Section 23.8, Proposition A.1 and erratum A-1. All labels of
this list refer to the original charts and all their errors
are functions on one phase torus. The tests also make sense
for just one selected label at a time.
-/

namespace SectionConjecture.LogBound.ProductDisks

noncomputable section

open Filter Topology MeasureTheory OAI.Analysis.Harmonic
open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit ShiftedLattice CAT
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost
open Construction JointPlan Flags Flags.PhaseTests

local instance : InterpolationSystem := recovery.sky

variable {P d n m : ℕ}

open Schanuel.Window VolumeComparison
variable {r : Regime} {k o ε a b : ℝ}

/-- One family of markings, counted with their windows on the
arithmetic list. -/
structure Grouped (r : Regime) (k : ℝ) (d : ℕ) where
  P : ℕ
  m : ℕ
  pos : 0 < m
  v : Fin m → Chart r k P d
  n : ℕ
  order : Fin n ≃ Fin m × Fin P

/-- The explicit contribution to the root mean square for this
choice of marking and window, in signal units. -/
def Grouped.read (q : Grouped r k d) (z : UnitAddTorus (Fin d)) (l : Fin q.n) :=
  let a := q.v (q.order l).1
  dist (a.w.I (a.window (q.order l).2) (a.join.attach (a.A z) (a.scalar z)))
    (a.u.copies _ (a.join.tensor a.target a.split)) / (a.R / √2)

/-- A finite list of analytic tests with the specified errors
and the allowances for the strict phase conditions. -/
structure Book (r : Regime) (k : ℝ) (d : ℕ) where
  size : ℕ
  group : Fin size → Grouped r k d
  allowance : Fin size → ℝ
  pos : ∀ j, 0 < allowance j
  boundary : Fin size → ℝ
  inner : Fin size → ℝ
  centre : Fin size → ℝ
  nonneg : ∀ j, 0 ≤ boundary j ∧ 0 ≤ inner j ∧ 0 ≤ centre j
  small : ∑ j, ((boundary j + inner j + centre j) / allowance j) ^ 2 < 1 / 2

namespace Book

variable (q : Book r k d)

/-- The exact window list fed into the register construction. -/
def list : ComplexList d where
  size := q.size
  n j := (q.group j).n
  windows j := Chart.windows (q.group j).v (q.group j).pos (q.group j).order
  allowance := q.allowance
  positive := q.pos
  b := q.boundary
  o := q.inner
  a := q.centre
  nonneg := q.nonneg
  small := q.small

/-- The error required at this index is the distance of the
specified states. -/
theorem error (j : Fin q.size) (z : UnitAddTorus (Fin d)) (l : Fin (q.group j).n) :
    (q.list.windows j).error z l = (q.group j).read z l :=
  rfl

/-- A good rotation gives precisely the demanded comparisons of
the combined states at all of their arithmetic labels. -/
theorem good (z : UnitAddTorus (Fin d)) :
    q.list.Good z ↔ ∀ j, Flags.rms ((q.group j).read z) < q.allowance j :=
  Iff.rfl

/-- Conditions for one label at one retained replica. Both input
estimates refer to the same chart that produced its windows. -/
def Fits (l : q.list.Label) : Prop :=
  ∃ ε : ℝ, Nonempty (((q.group l.1).v l.2).Estimates ε) ∧
    2 * ε ≤ q.boundary l.1 ∧ ε + r.ε ≤ q.inner l.1 ∧ ε ≤ q.centre l.1

/-- From the separate estimates on this label to the exact sampled
disk predicate required before phase selection. -/
theorem prepared {l : q.list.Label} (h : q.Fits l) :
    CirclesAt r k (q.list.windows l.1) (q.list.b l.1) (q.list.o l.1) (q.list.a l.1) l.2 := by
  obtain ⟨_, ⟨p⟩, hb, ho, ha⟩ := h
  exact Chart.circles (q.group l.1).v (q.group l.1).pos (q.group l.1).order l.2 p hb ho ha

end Book

end
end SectionConjecture.LogBound.ProductDisks
