import SectionConjecture.LogBound.PlaneAnchor.ProbeTwist

/-!
# Swept loops in a marked family

The basepoint may move freely, since its two tracks cancel in the boundary of the square.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing

open OAI.NumberTheory.Transcendence Betti
open scoped unitInterval

/-- The end loops of a cylinder have the same reading. -/
theorem loopValue_swept {Y A : Type} [TopologicalSpace Y] [AddCommGroup A]
    {x y : Y} (p : Path x x) (q : Path y y) (F : C(I × I, Y))
    (hp : ∀ u, F (0, u) = p u) (hq : ∀ u, F (1, u) = q u)
    (closed : ∀ t, F (t, 1) = F (t, 0)) (v : cohom A Y 1) :
    loopValue p v = loopValue q v := by
  let a : Path x y := ⟨⟨fun t => F (t, 0), by fun_prop⟩,
    (hp 0).trans p.source, (hq 0).trans q.source⟩
  obtain ⟨c, hc, rfl⟩ := Cx.cl_surj v
  rw [loopValue_cl p hc, loopValue_cl q hc]
  have h := Node.ProbeTwist.interval_square hc F p q a a hp hq (fun _ => rfl) closed
  rw [add_comm (pathEval a c)] at h
  exact add_right_cancel h

end SectionConjecture.LogBound.PlaneAnchor.Smoothing
