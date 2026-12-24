import SectionConjecture.LogBound.FinalReturns.Action
import SectionConjecture.LogBound.FinalReturns.Letter
import SectionConjecture.LogBound.PolynomialCopies.Effects

/-!
# The active part of the first correction

Section 18 (`sec:code4`), equation `eq:swA`. All extra
operations on this step come from N. A fixed polynomial or
scalar operation is allowed to have nonzero constant term
in the moving coordinate.
-/

namespace SectionConjecture.LogBound.FinalReturns

noncomputable section
open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid ValuedLattice DigitWindows Groups
open scoped Alphabet
open Filter Topology
open Flags DigitBlocks ScalarCopy Ranks Realization

variable {h d : ℕ}

open MarkedWires ShortTranslations
open FlagChanges
open OAI.NumberTheory.Transcendence.PadicSchanuel
variable {K : Region} {Z : Systems} {S : Polylogarithm.Shape}

open PolyAction PolynomialFrames
variable {I : Type} [Fintype I] [DecidableEq I] {d₀ : ℕ}

open RegisterMatch Matrix PolynomialCopies
variable (b : RegisterMatch.Layout Z S I d₀)
open MvPolynomial Polylogarithm
variable (p : S.O → S.S → MonomialWeights S.Q)
    (w : S.O → I → MonomialWeights S.Q)
    (N : Z.inputs.α → MonomialWeights S.Q)

/-- A polynomial has no monomials involving this variable. -/
def Independent {Q : Type} (i : Q) (P : MonomialWeights Q) : Prop :=
  ∀ a : Q →₀ ℕ, a i ≠ 0 → P.coeff a = 0

/-- Put one new operation on each N position of its own side. -/
def correction (o : S.O) (j : S.S) : MonomialWeights S.Q :=
  Sum.elim (fun _ => 0)
    (fun u : Bool × Row Z =>
      if u.1 = b.sides o then
        Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) N) u.2
      else 0)
    (b.slots j)

/-- Retain every old operation and include the new letters on N. -/
def tape : b.shape.Code :=
  code S b.positive b.anchor (p + correction b N) w

omit [Fintype I] [DecidableEq I] in
/-- The contribution from the two scalar lists, on one output.
The sum over the wrong side and the exclusive positions drops out. -/
theorem active (o : S.O) (u : Register Z K) (a : S.Q →₀ ℕ) (t : Word K) :
    ∑ j, C (b.scalars u j) * (C (↑((correction b N o j).coeff a) : Word K) *
      (dot a X - C t) ^ (S.index j - 1)) =
      letter (fun i => (↑((N i).coeff a) : Word K)) a t S.D
        (side u (b.sides o)).2.2.1 := by
  rw [← Equiv.sum_comp b.slots.symm]
  simp only [b.common, RegisterMatch.Layout.scalars, Function.comp_apply, correction,
    Equiv.apply_symm_apply, Fintype.sum_sum_type, Fintype.sum_prod_type]
  cases b.sides o <;> simp [letter, RegisterMatch.row]


end
end SectionConjecture.LogBound.FinalReturns
