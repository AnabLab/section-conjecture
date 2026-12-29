import SectionConjecture.LogBound.PlaneAnchor.GraphChange

/-!
# Cutting a graph return at its waist

C2 step 5. Start the graph loop of a return in the middle of the
non-tree crossing. The forward crossing is cut at the waist into two
halves, and so is the backward tree crossing of a joining edge. The
loop value does not change.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing.Necks.ReturnLegs

open OAI.NumberTheory.Transcendence Betti
open scoped unitInterval

variable {Y G O OC OJ : Type} [TopologicalSpace Y] [TopologicalSpace (Option G)]
    [TopologicalSpace O] [TopologicalSpace OC] [TopologicalSpace OJ]
    {near : C(O, Y)} {neck : C(Option G × I × Circle, Y)}
    {c : C(OC, O)} {j : C(OJ, O)} {join : G → Prop} {i : G}
    {t : I} (lo : Path ((0 : I), (1 : Circle)) (t, 1))
    (hi : Path (t, (1 : Circle)) ((1 : I), 1))

/-- The loop starts on the waist. For a joining edge the first half
ends on the tree waist. The two halves pinch to the paths on the
normalized curve and the joining line in that order. -/
def cutGraph (D : ReturnLegs near neck c j join i 1 1 1 1) :
    Path (collar neck (some i) (t, 1)) (collar neck (some i) (t, 1)) :=
  match D with
  | .self _ p =>
    ((hi.map (collar neck (some i)).continuous).trans p.path).trans
      (lo.map (collar neck (some i)).continuous)
  | .joining _ p q =>
    (((hi.map (collar neck (some i)).continuous).trans p.path).trans
      (hi.map (collar neck none).continuous).symm).trans
        (((lo.map (collar neck none).continuous).symm.trans q.path).trans
          (lo.map (collar neck (some i)).continuous))

/-- C2.5 and C2.16 of #2721, trperiod, Lemma `lem:gen`. Cutting the
two crossings does not alter the functional of this graph row. -/
theorem cutGraph_value (D : ReturnLegs near neck c j join i 1 1 1 1)
    (h : (lo.trans hi).Homotopic (crossing (.const I 1)))
    (u : cohom ℚ Y 1) :
    loopValue (cutGraph lo hi D) u =
      loopValue (D.graph (crossing (.const I 1)) (crossing (.const I 1))) u := by
  obtain ⟨d, hd, rfl⟩ := Cx.cl_surj u
  -- Derived from `h` so that the crossing keeps the endpoints it has in `graph`.
  have cut (e : Option G) := (pathEval_homotopic hd (h.map (collar neck e))).symm
  simp only [Path.map_trans, pathEval_trans hd] at cut
  cases D with
  | self _ p =>
    simp only [cutGraph, graph, back, loopValue_cl _ hd, pathEval_trans hd, cut]
    abel
  | joining _ p q =>
    simp only [cutGraph, graph, back, loopValue_cl _ hd, pathEval_trans hd, pathEval_symm hd,
      cut]
    abel

end SectionConjecture.LogBound.PlaneAnchor.Smoothing.Necks.ReturnLegs
