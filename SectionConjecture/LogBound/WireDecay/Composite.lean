import SectionConjecture.LogBound.WireDecay.Gates
import SectionConjecture.LogBound.WindowReindex.Product

/-!
# Common bounds of composite valued gates

Lemma 22.1 (`lem:compile5`, trmean.tex l.57–60) and the Addendum to it, (W5) (l.1202, 1215), at a
receiver. The gate of a leaf is a port permutation followed by the leaf gate of the marking
(the plan for Lemma 22.1 on #2100). Composing two gates (`WindowReindex.product`, the second
argument first) adds their common bounds, and a permutation costs nothing (`WireDecay.perm`), so
a permutation before a gate keeps its common bound.

* `Within.product`: composition adds the common bounds.
* `Within.mul_perm`: a permutation before the gate keeps its common bound.
-/

namespace SectionConjecture.LogBound.WireDecay

open OAI.NumberTheory.Transcendence
open Schanuel.Presentation PadicSchanuel.LocalWeights ValuedAction

variable [HasFullValueGroup] {ι : Type} {W : ValuedEnvironment ι} {R : Reg ι}

/-- **Composition adds the common bounds.** If `T` and `S` have the common bounds `a` and `b`,
the gate `WindowReindex.product T S` (first `S`, then `T`) has the common bound `a + b`. -/
theorem Within.product {T S : Gate W R} {a b : ℝ} (h : Within T a) (k : Within S b) :
    Within (WindowReindex.product T S) (a + b) := by
  refine ⟨?_, ?_⟩
  · filter_upwards [h.1, k.1] with i hi ki
    rw [add_div]
    exact hi.mul ki
  · filter_upwards [h.2, k.2] with i hi ki
    rw [add_comm, add_div]
    exact ki.mul hi

/-- **A permutation before a gate keeps its common bound**: the matrices of
`WindowReindex.product T (Gate.perm W R f)` are `T i * P_{f i}`. -/
theorem Within.mul_perm {T : Gate W R} {d : ℝ} (h : Within T d) (f : ∀ i, Equiv.Perm (R i)) :
    Within (WindowReindex.product T (Gate.perm W R f)) d := by
  simpa only [add_zero] using h.product (perm W R f)

end SectionConjecture.LogBound.WireDecay
