import SectionConjecture.LogBound.RankTests.Table

/-!
# The numeric data of the jet table

Lemma 17.1. Active length and uncharged lengths can be averaged
before computing any row. In particular the subtraction of the
one omitted quotient in G is affine in these six quantities.
-/

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence.PeriodBounds
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open Filter Topology

namespace SectionConjecture.LogBound.RankProfiles

noncomputable section

open Ranks

/-- The active length and the five uncharged lengths in
Lemma 17.1. The jet dimensions are fixed separately. -/
inductive Slot
  | eta
  | scalar
  | base
  | eqs
  | inputs
  | output
  deriving DecidableEq

instance : Fintype Slot :=
  ⟨{.eta, .scalar, .base, .eqs, .inputs, .output}, by intro i; cases i <;> simp⟩

/-- Numerical data varying over the measured entries. -/
abbrev Data := Slot → ℝ

/-- The rows in the order of the table. -/
inductive Row
  | PI
  | equations
  | pc
  | pcC
  | top
  | G
  | CX
  | C
  | CXO
  | CN

variable {h d R : ℕ} (H : Ranks.Hodge h d R)

/-- Use the given dimensions, indices and omitted quotient. -/
def model (x : Data) : Ranks.Hodge h d R :=
  { H with
    L := x .scalar
    base := x .base
    eqs := x .eqs
    X := x .inputs
    out := x .output }

/-- The numerical bound in a row, with no measured readings. -/
def value (i : Row) (x : Data) : ℝ :=
  let B := (model H x).costs
  let η := x .eta
  match i with
  | .PI => B.base + B.full η + B.eqs - 2 * η * B.charges.sumX
  | .equations => B.base + B.eqs - 2 * η * B.charges.sumC
  | .pc => B.base + B.L - 2 * η * R
  | .pcC => B.base + 2 * B.L - 2 * η * R
  | .top => B.base + B.full η + B.eqs + 2 * B.X + B.L + B.out
  | .G => B.base + B.hyperplane η + B.eqs + B.X - 2 * η * B.sumG
  | .CX => B.L + B.X - 2 * η * B.sumCX
  | .C => B.L - 2 * η * R
  | .CXO => B.L + B.X + B.out
  | .CN => B.L + B.X - 2 * η * B.sumCN

/-- Affinity of the actual table, holding the rank contributions
and Hodge indices fixed. -/
theorem linear_part (i : Row) (x y : Data) (t : ℝ) :
    value H i (x + t • y) = value H i x + t * (value H i y - value H i 0) := by
  cases i <;>
    simp only [value, model, Ranks.Hodge.costs, Costs.charges, Costs.full,
      Costs.hyperplane, Costs.sumG, Costs.sumCX, Costs.sumCN, Pi.add_apply,
      Pi.smul_apply, Pi.zero_apply, smul_eq_mul] <;> ring!

end
end SectionConjecture.LogBound.RankProfiles
