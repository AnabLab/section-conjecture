import SectionConjecture.LogBound.PlaneAnchor.JoiningSplit

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing.Necks.ReturnLegs

open OAI.NumberTheory.Transcendence Betti
open scoped unitInterval

/-- Start at the node of the non-tree crossing. The normalized route runs
from the upper branch, along the exterior leg, to the lower branch. -/
theorem self_split {G X O OC OJ A : Type} [TopologicalSpace (Option G)]
    [TopologicalSpace X] [TopologicalSpace O] [TopologicalSpace OC] [TopologicalSpace OJ]
    [AddCommGroup A] {old : C(O, X)} {cone : C(Option G × I × Circle, X)}
    {c : C(OC, O)} {j : C(OJ, O)} {join : G → Prop} {i : G}
    (h : ¬join i) (z w : C(I, Circle)) (t : I)
    (l : Leg old c (collar cone (some i) (1, z 1)) (collar cone (some i) (0, z 0)))
    (a : cohom A X 1) :
    let D := self (j := j) (a := w 0) (b := w 1) h l
    let Q := (crossing z).map (collar cone (some i)).continuous
    let u : Path (Q t) (Q t) := ((Q.subpath t 1).trans l.path).trans (Q.subpath 0 t)
    loopValue (D.graph (crossing z) (crossing w)) a = loopValue u a := by
  intro D Q u
  obtain ⟨d, hd, rfl⟩ := Cx.cl_surj a
  -- Cutting `Q` at `t` splits its reading into those of the two pieces.
  have split : pathEval (Q.subpath 0 t) d + pathEval (Q.subpath t 1) d = pathEval Q d := by
    rw [← pathEval_trans hd,
      pathEval_homotopic hd (Path.Homotopic.subpath_trans_subpath Q 0 t 1),
      Path.subpath_zero_one, pathEval_cast]
  have hD : loopValue (D.graph (crossing z) (crossing w)) ((cochain A X).cl d) =
      pathEval Q d + pathEval l.path d :=
    ReturnLegs.graph_formula (.self h l) (crossing z) (crossing w) hd
  -- The leg meets `Q` only up to unfolding the crossing: expand, then compare by `exact`.
  have hu : pathEval u d =
      pathEval (Q.subpath t 1) d + pathEval l.path d + pathEval (Q.subpath 0 t) d := by
    have e := pathEval_trans hd ((Q.subpath t 1).trans l.path) (Q.subpath 0 t)
    rw [pathEval_trans hd (Q.subpath t 1) l.path] at e
    exact e
  rw [hD, loopValue_cl _ hd, hu, ← split]
  abel

end SectionConjecture.LogBound.PlaneAnchor.Smoothing.Necks.ReturnLegs
