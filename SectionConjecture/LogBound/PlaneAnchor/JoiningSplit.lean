import Mathlib.Topology.Subpath
import SectionConjecture.LogBound.PlaneAnchor.PushedCycles

/-!
# Cut the two collapsed crossings at their nodes

C2.16a of #2721 and doubt 6 of #3672. The upper branch is on the curve
and the lower one on the joining line. The tree node is P, the other
node Q. Both paths on the right are given in the order P to Q.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing.Necks.ReturnLegs
open OAI.NumberTheory.Transcendence Betti
open scoped unitInterval

/-- Use on the joining branch of `Loops.pushed_graph`. The midpoint
values of the two cone paths are the marked nodes by the pinch law.
No regularity of the paths or divisibility of the coefficients is needed. -/
theorem joining_split {G X O OC OJ A : Type} [TopologicalSpace (Option G)]
    [TopologicalSpace X] [TopologicalSpace O] [TopologicalSpace OC] [TopologicalSpace OJ]
    [AddCommGroup A] {old : C(O, X)} {cone : C(Option G × I × Circle, X)}
    {c : C(OC, O)} {j : C(OJ, O)} {join : G → Prop} {i : G}
    (h : join i) (z w : C(I, Circle)) (t : I)
    (l : Leg old c (collar cone (some i) (1, z 1)) (collar cone none (1, w 1)))
    (k : Leg old j (collar cone none (0, w 0)) (collar cone (some i) (0, z 0)))
    (a : cohom A X 1) :
    let D := joining h l k
    let P := (crossing w).map (collar cone none).continuous
    let Q := (crossing z).map (collar cone (some i)).continuous
    let u : Path (P t) (Q t) :=
      (((P.subpath t 1).trans l.path.symm).trans (Q.subpath t 1).symm)
    let v : Path (P t) (Q t) :=
      (((P.subpath 0 t).symm.trans k.path).trans (Q.subpath 0 t))
    loopValue (D.graph (crossing z) (crossing w)) a =
      loopValue (u.symm.trans v) a := by
  intro D P Q u v
  obtain ⟨d, hd, rfl⟩ := Cx.cl_surj a
  -- Cutting a path at `t` splits its reading into those of the two pieces.
  have split {x y : X} (γ : Path x y) :
      pathEval (γ.subpath 0 t) d + pathEval (γ.subpath t 1) d = pathEval γ d := by
    rw [← pathEval_trans hd,
      pathEval_homotopic hd (Path.Homotopic.subpath_trans_subpath γ 0 t 1),
      Path.subpath_zero_one, pathEval_cast]
  have hD : loopValue (D.graph (crossing z) (crossing w)) ((cochain A X).cl d) =
      pathEval Q d + (pathEval l.path d - pathEval P d + pathEval k.path d) :=
    ReturnLegs.graph_formula (.joining h l k) (crossing z) (crossing w) hd
  -- The inner endpoints of `u` and `v` agree with the legs only up to unfolding the
  -- crossings: expand each concatenation, then compare by `exact`.
  have hu : pathEval u d =
      pathEval (P.subpath t 1) d + pathEval l.path.symm d + pathEval (Q.subpath t 1).symm d := by
    have e := pathEval_trans hd ((P.subpath t 1).trans l.path.symm) (Q.subpath t 1).symm
    rw [pathEval_trans hd (P.subpath t 1) l.path.symm] at e
    exact e
  have hv : pathEval v d =
      pathEval (P.subpath 0 t).symm d + pathEval k.path d + pathEval (Q.subpath 0 t) d := by
    have e := pathEval_trans hd ((P.subpath 0 t).symm.trans k.path) (Q.subpath 0 t)
    rw [pathEval_trans hd (P.subpath 0 t).symm k.path] at e
    exact e
  rw [hD, loopValue_cl _ hd, pathEval_trans hd u.symm v, pathEval_symm hd u, hu, hv,
    pathEval_symm hd l.path, pathEval_symm hd (Q.subpath t 1), pathEval_symm hd (P.subpath 0 t),
    ← split P, ← split Q]
  abel

end SectionConjecture.LogBound.PlaneAnchor.Smoothing.Necks.ReturnLegs
