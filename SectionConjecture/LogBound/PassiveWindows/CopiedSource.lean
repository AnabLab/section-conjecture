import SectionConjecture.LogBound.MarkedCatalogue.MarkedOrder
import SectionConjecture.LogBound.PassiveWindows.MarkedSource

/-!
# Native sources on a common arithmetic list

Proof-PrescribedRows §§8–9, Proof-NativePanel §4 and trchoice 425–438.
Copy each program at infinity as a whole, keeping its window count.
At the longer arithmetic order both directions of the test remain
the original directed programs, and the full-array budgets scale
exactly with the number of markings.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PassiveWindows

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit ShiftedLattice CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost
open Construction JointPlan Flags ProductDisks
open Schanuel.Pairing WindowErrors FinitePanels Volume OperandTests
open scoped Classical

local instance copyInterpolation : InterpolationSystem := recovery.sky

attribute [local instance] Arch.nonzero
attribute [local instance] Operands.lattice Operands.book Operands.metric Operands.priced

variable {N m d n : ℕ} {r : Regime} {k : ℝ} {Γ : Type}
  {β ε : ℝ} {z : UnitAddTorus (Fin d)} {X : Γ → ℝ} {op : Operands.{1} n}
  {q : Grouped r k d}

namespace MarkedSource

variable (s : MarkedSource q m z X op β ε)
  (c : WindowCopies N n) (b : WindowCopies N q.n)

/-- The actual program in the copied group agrees with the original
one in both orders, including the permutation of windows within its
marking. -/
theorem programs_pad (i : Fin N) :
    letI := s.nz
    letI : NeZero (q.pad b).P := s.nz
    programs (q := q.pad b) (p := fun j => s.p (q.original b j))
      (fun j => s.a (q.original b j)) (c.matching b s.e) i =
    programs s.a s.e (c.index i) := by
  let _ := s.nz
  let f := fun z : Fin q.m × Fin q.P =>
    (s.a z.1).program.entry (PassiveWindows.order (q.v z.1) z.2)
  exact congrArg f (q.matching_order b c s.e i)

/-- The priced operand of the copied program is precisely the
operand of the arithmetic list read with its copy numbering. -/
theorem prices_pad :
    letI : NeZero (q.pad b).P := s.nz
    prices (q := q.pad b) (p := fun j => s.p (q.original b j))
      (fun j => s.a (q.original b j)) (c.matching b s.e) c.pos s.hr =
    c.operands op := by
  let _ := s.nz
  have h := funext (s.programs_pad c b)
  refine Eq.trans ?_ (congrArg c.operands s.same)
  exact congrArg (fun g : Fin N → Reverse.Arch s.u s.v q.P =>
    WindowPrice.operands (fun j => (g j).forward) c.pos s.hr) h

/-- Use any fixed chart numbering. The matching to it can use
the order of the original terms at the selected phase. -/
def pad : MarkedSource (q.pad b) m z X (c.operands op) β ε :=
  letI := s.nz
  letI : NeZero (q.pad b).P := s.nz
  { nz := s.nz
    α := s.α
    u := s.u
    v := s.v
    p j := s.p (q.original b j)
    a j := s.a (q.original b j)
    e := c.matching b s.e
    lift j := s.lift (q.original b j)
    hn := c.pos
    hr := s.hr
    same := s.prices_pad c b
    b j := s.b (q.original b j)
    scale j := s.scale (q.original b j)
    first := q.sum_original_le b
      (fun j => dist ((s.a j).program.output s.u) (s.a j).moving ^ 2) s.first
    second := q.sum_original_le b
      (fun j => dist ((s.a j).program.output s.v) (s.a j).target ^ 2) s.second
    cost := q.sum_original_le b (fun j => ((s.p j).program.cost z) ^ 2) s.cost
    scalar := q.sum_original_le b (fun j => dist (s.p j).b (s.b j) ^ 2) s.scalar
    geometric := q.sum_original_le b
      (fun j => ((s.a j).geometric (s.b j) - X (s.lift j) * signal k m) ^ 2) s.geometric }

/-- Copying the arithmetic list preserves the lift at every position. -/
@[simp] theorem pad_index (i : Fin N) : (s.pad c b).index i = s.index (c.index i) :=
  congrArg s.lift (congrArg Prod.fst (q.matching_order b c s.e i))

end MarkedSource

end
end SectionConjecture.LogBound.PassiveWindows
