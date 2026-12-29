import SectionConjecture.LogBound.OperandLetters.Five

/-!
# One approximation budget for the common tests

For trmean, Lemma `lem:compile5`, lines 63–65 and 89–106, and the
uniformity paragraph of the addendum's Proposition 38. Take the finite
maximum of the block-tree costs before choosing the cutoff and mesh.
The four common tests then have literally the same compiled left term,
as well as the same raw left tree. The H arc has its separate design.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.OperandLetters.Five

open OAI.NumberTheory.Transcendence Schanuel

variable (W : Five)

/-- A bound for both trees of every common test, before choosing any
signal, gate family or marking. The dummy common H test repeats F. -/
def commonCost : ℕ :=
  Finset.univ.sup fun t : Test => (W.ordinary t).pair.N

/-- The original costs fit the single finite-family budget. -/
theorem ordinary_cost_le (t : Test) (e : Bool) :
    ((W.ordinary t).pair.tree e).cost ≤ W.commonCost :=
  ((W.ordinary t).pair.cost e).trans
    (Finset.le_sup (f := fun t : Test => (W.ordinary t).pair.N) (Finset.mem_univ t))

/-- Choose the cutoff and mesh once, for the maximum cost of the
common tests. No gate entry or raw scale enters this choice. -/
def commonBudget : SignalTerms.Budget (GatedTrees.law W.common.positive W.common.K)
    W.commonCost W.common.ζ :=
  Classical.choice (SignalTerms.prepare _ _ W.common.step)

/-- The original pair of raw trees, with the budget shared by the
common tests. Only its numerical approximation parameters change. -/
def commonPair (t : Test) :
    GatedTrees.Pair W.common.α W.common.positive W.common.K W.common.ζ where
  o := W.common.pair.o
  tree := (W.ordinary t).pair.tree
  N := W.commonCost
  cost := W.ordinary_cost_le t
  b := W.commonBudget

/-- The shared budget retains both original raw trees. -/
@[simp]
theorem commonPair_tree (t : Test) (e : Bool) :
    (W.commonPair t).tree e = (W.ordinary t).pair.tree e := rfl

/-- The clipping letter is still the literal identity letter. -/
@[simp]
theorem commonPair_o (t : Test) : (W.commonPair t).o = .base := rfl

/-- All common pairs use the same cutoff and mesh, with a bound on
the entire block tree rather than on the number of samples. -/
theorem commonPair_budget (t : Test) : (W.commonPair t).b = W.commonBudget := rfl

/-- Compiling the common left tree now gives the identical term for
all four tests, at every raw scale. Equality of raw trees alone would
not identify terms compiled with independently chosen budgets. -/
theorem commonPair_term_left (R : ℝ) (t : Test) :
    (W.commonPair t).term R false = (W.commonPair .F).term R false :=
  congrArg (fun T : SignalTerms.Tree W.common.α =>
    T.term W.common.pair.o W.commonBudget.H W.commonBudget.δ R) (W.issued_internal t)

/-- The left strip also agrees before and after restoring the signal. -/
theorem commonPair_radius_left (R : ℝ) (t : Test) :
    (W.commonPair t).radius R false = (W.commonPair .F).radius R false :=
  congrArg (fun T : SignalTerms.Tree W.common.α =>
    R * T.width W.commonBudget.H W.commonBudget.δ) (W.issued_internal t)

/-- Changing the budget leaves the geodesic evaluations used by the
receiver and complex template estimates unchanged. -/
theorem commonPair_value {X : Type*} [MetricSpace X] [CAT.Space X]
    (t : Test) (f : W.common.α → X) (e : Bool) :
    ((W.commonPair t).tree e).value f = ((W.ordinary t).pair.tree e).value f := rfl

/-- One strip bound for all the common tests and both directions,
chosen before the signal or gate evaluations. -/
def commonWidth : ℝ :=
  Finset.univ.sup' ⟨Test.F, Finset.mem_univ _⟩ fun t : Test => (W.commonPair t).width

/-- Each common pair's two-sided width lies below the shared bound. -/
theorem commonPair_width_le (t : Test) : (W.commonPair t).width ≤ W.commonWidth :=
  Finset.le_sup' (fun t : Test => (W.commonPair t).width) (Finset.mem_univ t)

/-- The same signal multiple bounds every output strip at either
place, so the common tail law may be fixed for the whole family. -/
theorem commonPair_radius_le {R : ℝ} (hR : 0 < R) (t : Test) (e : Bool) :
    (W.commonPair t).radius R e ≤ R * W.commonWidth :=
  ((W.commonPair t).cap hR e).trans
    (mul_le_mul_of_nonneg_left (W.commonPair_width_le t) hR.le)

end SectionConjecture.LogBound.OperandLetters.Five
