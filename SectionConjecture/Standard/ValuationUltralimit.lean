import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Ultralimits of valuation rings

The space of valuation rings of a field is compact: a family `W i` of valuation rings has a limit
along every ultrafilter `U`, the ring of the elements that lie in `W i` for `U`-almost all `i`
(`ultralimit`). It is used for decomposition fields in `Standard/DecompositionFieldLimit.lean` and
for the valuation at a node of infinite thickness in `Standard/NodeInvariantValuation.lean`.
-/

open Filter

namespace SectionConjecture.Standard.DecompositionFieldLimit

open _root_.ValuationSubring

/-- The limit of a family of valuation rings along an ultrafilter. -/
def ultralimit {I L : Type*} [Field L] (U : Ultrafilter I) (W : I → ValuationSubring L) :
    ValuationSubring L where
  carrier := {x | ∀ᶠ i in U, x ∈ W i}
  mul_mem' hx hy := by filter_upwards [hx, hy] with i h h' using mul_mem h h'
  one_mem' := Eventually.of_forall fun i => (W i).one_mem
  add_mem' hx hy := by filter_upwards [hx, hy] with i h h' using add_mem h h'
  zero_mem' := Eventually.of_forall fun i => (W i).zero_mem
  neg_mem' hx := by filter_upwards [hx] with i h using neg_mem h
  mem_or_inv_mem' x := Ultrafilter.eventually_or.mp
    (Eventually.of_forall fun i => (W i).mem_or_inv_mem x)

/-- An element lies in the ultralimit if and only if it lies in almost all of the rings. -/
theorem mem_ultralimit {I L : Type*} [Field L] {U : Ultrafilter I} {W : I → ValuationSubring L}
    {x : L} : x ∈ ultralimit U W ↔ ∀ᶠ i in U, x ∈ W i := Iff.rfl

end SectionConjecture.Standard.DecompositionFieldLimit
