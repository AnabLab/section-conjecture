import SectionConjecture.LogBound.MeasuredFlags.Steps
import SectionConjecture.LogBound.MeasuredFlags.Sum

/-!
# The five measured lengths

Lemmas 16.1 and 17.3. The common centre uses one product of
states even as ν varies. The first level of the arc contributes
both terms of H. Every level is read with the original weights.
-/

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence.PeriodBounds
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open Filter Topology

namespace SectionConjecture.LogBound.MeasuredFlags

noncomputable section

open Ranks Flags DigitBlocks
open Active Active.Stage

variable {u v w : ℕ → ℕ} {c N h d : ℕ} {U : Ultrafilter (Stage u v c)}
variable {hU : Tendsto Stage.world U.toFilter World.good}
variable (p : Diagram h d) [∀ k, Alphabet (p.A k)] [∀ k, Alphabet (p.B k)]
variable {a : ℕ → Registers} [∀ k, Alphabet (a k).A] [∀ k, Alphabet (a k).B]
variable {P : States p.r w u v c} {Q : States a w u v c}

variable (x : Values P hU) (y : Values Q hU)

/-- One table of measured values for the entire diagram. -/
def table : Readings h d (Restrictions p.A) :=
  p.readings x.m x.n a y.m y.n

/-- A common calculation is available without any additional rank
or approximation hypotheses. -/
def common : CommonData ((indices hU).map w) (table p x y) :=
  p.common x.m x.n a y.m y.n x.pair x.hot

/-- One arc calculation for H. -/
theorem report_H (b : Ready Q hU N) :
    Reports Q U (Steps.H a).Y (Steps.H a).n (table p x y).H := by
  apply Gives.single
  exact y.pair_limit b (fun k => (a k).G) (fun k => (a k).cn)

variable (b : Ready P hU N)
include b

/-- The whole first-register copy. -/
theorem report_E :
    Reports P U (Steps.E p.r).Y (Steps.E p.r).n (table p x y).allA := by
  apply Gives.single
  exact x.copy b ⊤

/-- The graph measures the whole second register. -/
theorem report_graph :
    Reports P U (Steps.graph p.r).Y (Steps.graph p.r).n (table p x y).allB := by
  apply Gives.single
  exact x.graph b

/-- Both leading levels of F are ordinary products. -/
theorem report_F :
    Reports P U (Steps.F p).Y (Steps.F p).n (table p x y).F := by
  rw [Readings.F, add_assoc]
  refine Reports.cons (x.plain b (fun k => (p.r k).plus) ⊤) ?_
  refine Reports.cons (x.plain b (fun k => (p.r k).plus) (fun k => (p.r k).cxo)) ?_
  apply x.tail b (fun j k => (p.r k).U (j+1))
  intro j hj k
  change j < p.s at hj
  change (p.r k).F (j+3) = _
  rw [Registers.F, p.count, ite_eq_left hj]

/-- V has a top, an ordinary product, and two sheared pairs
before its trailing copies. The cuts use the requested kernel. -/
theorem report_V (ν : Request h d) :
    Reports P U (Steps.V p ν).Y (Steps.V p ν).n ((table p x y).V ν) := by
  rw [Readings.V, add_assoc, add_assoc, add_assoc]
  refine Reports.cons (x.top b) ?_
  refine Reports.cons (x.plain b (fun k => (p.r k).full) ⊤) ?_
  refine Reports.cons (x.pair_limit b (fun k => (p.r k).plus) (fun k => (p.r k).cx)) ?_
  refine Reports.cons (x.pair_limit b (fun k => ((p.layout k).atRequest ν).D 0)
    (fun k => (p.r k).c)) ?_
  apply x.tail b (fun j k => ((p.layout k).atRequest ν).D (j+1))
  intro j hj k
  change j < p.s at hj
  change ((p.layout k).atRequest ν).V (j+5) = _
  rw [Registers.V, ite_eq_left (show j < ((p.layout k).atRequest ν).s from
    hj.trans_eq (p.count k).symm)]
  rfl

end
end SectionConjecture.LogBound.MeasuredFlags
