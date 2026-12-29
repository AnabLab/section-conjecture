import SectionConjecture.LogBound.PlaneAnchor.SmoothJoin
import SectionConjecture.LogBound.PlaneAnchor.SmoothBetti

/-!
# A smooth loop representing the sum of the marked paths

The path used for evaluation is the restriction of the real-time function
used for differentiation. Passing to the loop at the initial point does
not change any of the path evaluations.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Clock

open scoped unitInterval
open OAI.NumberTheory.Transcendence.Betti

variable {X : Type} [TopologicalSpace X] {n : ℕ} {p : Fin (n+1) → X}
  (q : ∀ i : Fin n, Path (p i.castSucc) (p i.succ)) (hn : 0 < n)

include hn in
/-- The joined function passes through each vertex at its designated cut. -/
theorem vertex (i : Fin (n+1)) : join q (cut i) = p i := by
  cases i using Fin.cases with
  | zero =>
    let j : Fin n := ⟨0, hn⟩
    have h : j.castSucc = 0 := rfl
    simpa only [atTime, mul_zero, add_zero, h, rest_zero, Path.source] using
      on_piece q j (Set.left_mem_Icc.mpr zero_le_one)
  | succ i =>
    simpa only [atTime, mul_one, add_sub_cancel, rest_one, Path.target] using
      on_piece q i (Set.right_mem_Icc.mpr zero_le_one)

/-- The actual path on the unit interval. -/
def path : Path (p 0) (p (Fin.last n)) where
  toFun t := join q t
  continuous_toFun := continuousOn_iff_continuous_domRestrict.mp (continuous_join q hn)
  source' := by
    change join q 0 = _
    simpa only [start] using vertex q hn 0
  target' := by
    change join q 1 = _
    simpa only [finish hn] using vertex q hn (Fin.last n)

/-- Identify the two endpoints using the closing equality. -/
def loop (closed : p 0 = p (Fin.last n)) : Path (p 0) (p 0) :=
  (path q hn).cast rfl closed

theorem loop_apply (closed : p 0 = p (Fin.last n)) (t : I) :
    join q t = loop q hn closed t := rfl

variable {A : Type} [AddCommGroup A] {c : (cochain A X).E 1}

/-- The reparametrized sum holds for every cocycle and without a closing hypothesis. -/
theorem path_eval (hc : (cochain A X).Cycle c) :
    pathEval (path q hn) c = ∑ i, pathEval (q i) c := by
  refine path_sum (path q hn) q (fun i => ⟨cut i, cut_mem i⟩)
    (Subtype.ext (start n)) (Subtype.ext (finish hn))
    (fun t => rest t) (continuous_rest.comp continuous_subtype_val)
    rest_zero rest_one ?_ hc
  intro i t
  change join q ((1 - (t : ℝ)) * cut i.castSucc + t * cut i.succ) = _
  rw [show (1 - (t : ℝ)) * cut i.castSucc + t * cut i.succ = atTime i t by
    unfold atTime
    ring]
  exact on_piece q i t.property

/-- Betti readings of the smooth loop use the original marked arcs. -/
theorem loop_value (closed : p 0 = p (Fin.last n)) (hc : (cochain A X).Cycle c) :
    loopValue (loop q hn closed) ((cochain A X).cl c) = ∑ i, pathEval (q i) c := by
  rw [loopValue_cl _ hc, loop, pathEval_cast]
  exact path_eval q hn hc

end SectionConjecture.LogBound.PlaneAnchor.Clock
