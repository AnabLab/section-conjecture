import SectionConjecture.LogBound.PassiveWindows.Terms

/-!
# The marked arithmetic order and its auxiliary measurements

Sections 21 and 23.8. Vary the board, enumeration and final
isometry with the marking. Each marking uses a single program
for its whole array.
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

open Volume OperandTests
attribute [local instance] Arch.nonzero
attribute [local instance] Operands.lattice Operands.book Operands.metric Operands.priced

variable {q : ProductDisks.Grouped r k d} [NeZero q.P]
    {p : ∀ j, Factors (q.v j)} (a : ∀ j, Terms u v (p j))
    (e : Fin n ≃ Fin q.n) {R : ℝ} (hn : 0 < n) (hr : 0 < R)

/-- One order taking all the board-specific enumerations into account. -/
def labels (q : ProductDisks.Grouped r k d) (e : Fin n ≃ Fin q.n) :
    Fin n ≃ Fin q.m × Fin q.P :=
  (e.trans q.order).trans (Equiv.prodCongrRight fun j => order (q.v j))

/-- The full arithmetic test including its ordering at infinity. -/
abbrev programs := Arch.list (fun j => (a j).program) (labels q e)

/-- The forward prices of the compiled arithmetic terms. -/
abbrev prices : Operands.{1} n :=
  WindowPrice.operands (fun i => (programs a e i).forward) hn hr

/-- Both operands of the actual calculation in those spaces. -/
def endpoints : OperandTests.Points (prices a e hn hr) :=
  Arch.points (fun j => (a j).program) (labels q e) hn hr
    (fun j => (a j).moving) (fun j => (a j).target)

/-- Insert just the prescribed passive factor on each label. -/
def attach (i : Fin n) (x : (prices a e hn hr).X i) :
    Row (fun j => (p j).program) e i :=
  (a (q.order (e i)).1).inclusion x

/-- The larger complex space need only receive the arithmetic points. -/
theorem embeds (i : Fin n) : Isometry (attach a e hn hr i) :=
  (a (q.order (e i)).1).preserves

/-- Every point of the arithmetic list has its actual analytic slot. -/
theorem left_eq (i : Fin n) :
    attach a e hn hr i ((endpoints a e hn hr).x i) =
      FinitePanels.left (fun j => (p j).program) e i :=
  (a (q.order (e i)).1).moving_eq (q.order (e i)).2

/-- Pay the approximation of the full program only once,
before selecting any of its windows. -/
theorem second {β : ℝ}
    (hx : ∑ j, dist ((a j).program.output u) (a j).moving ^ 2 ≤ q.m * (β * R) ^ 2)
    (hy : ∑ j, dist ((a j).program.output v) (a j).target ^ 2 ≤ q.m * (β * R) ^ 2) :
    (compiled _).Close (endpoints a e hn hr) β :=
  Arch.second (fun j => (a j).program) (labels q e) hn hr
    (fun j => (a j).moving) (fun j => (a j).target) hx hy

variable (b : ∀ j, Hall (q.v j).F.C ((q.v j).Y ◇ (p j).q.reg))

/-- The point compared with the original measurement is the
geometric reading before any of the windows have been taken. -/
theorem measured :
    reading p e (prices a e hn hr) (attach a e hn hr) (endpoints a e hn hr) b =
      fun i => let j := (q.order (e i)).1
        (a j).geometric (b j) / R := by
  funext i
  let j := (q.order (e i)).1
  exact congrArg (· / R) ((a j).geometric_eq (b j) (labels q e i).2)

/-- At a good rotation, compare the actual pair of operands with
the prescribed distances. None of the hypotheses involves the
error on a single window of the moving factor. -/
theorem close {δ η β ρ : ℝ} (z : UnitAddTorus (Fin d)) (D : Fin n → ℝ)
    (hδ : 0 ≤ δ) (hR : ∀ j, R = (q.v j).panel.R)
    (hc : ∑ j, ((p j).program.cost z) ^ 2 ≤ q.m * (δ * R) ^ 2)
    (hp : Flags.rms (q.read z) < η)
    (hs : Flags.rms (fun i => let j := (q.order (e i)).1
      dist (p j).b (b j) / R) ≤ β)
    (hd : Flags.rms ((fun i => let j := (q.order (e i)).1
      (a j).geometric (b j) / R) - D) ≤ ρ) :
    Flags.rms ((endpoints a e hn hr).distances - D) < δ + η + (β + ρ) := by
  refine realization p e z (prices a e hn hr) (attach a e hn hr) (endpoints a e hn hr) b
    hδ hR hc hp (embeds a e hn hr) (left_eq a e hn hr) D hs ?_
  rwa [measured]

end
end SectionConjecture.LogBound.PassiveWindows
