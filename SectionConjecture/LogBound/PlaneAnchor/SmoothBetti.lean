import OAI.NumberTheory.Transcendence.Geo.Betti.Path
import Mathlib.Topology.Subpath

/-!
# Betti evaluation of a subdivided path

Use the cocycle values on initial subpaths as partial sums. Homotopy
invariance removes the change of speed on each piece, even when the
parametrization has stationary intervals.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Clock

open scoped unitInterval
open OAI.NumberTheory.Transcendence.Betti

variable {X A : Type} [TopologicalSpace X] [AddCommGroup A]
  {n : ℕ} {x y : X} {u v : Fin n → X}

/-- Reparametrizing each piece with the same clock preserves their total Betti value. -/
theorem path_sum (p : Path x y) (q : ∀ i, Path (u i) (v i)) (cuts : Fin (n + 1) → I)
    (h0 : cuts 0 = 0) (h1 : cuts (Fin.last n) = 1)
    (param : I → I) (hp : Continuous param) (hp0 : param 0 = 0) (hp1 : param 1 = 1)
    (agree : ∀ i t, (p.subpath (cuts i.castSucc) (cuts i.succ)) t = q i (param t))
    {c : (cochain A X).E 1} (hc : (cochain A X).Cycle c) :
    pathEval p c = ∑ i, pathEval (q i) c := by
  let V (j : Fin (n + 1)) := pathEval (p.subpath 0 (cuts j)) c
  have step (i : Fin n) : V i.succ = V i.castSucc + pathEval (q i) c := by
    have he := pathEval_homotopic hc
      (Path.Homotopic.subpath_trans_subpath p 0 (cuts i.castSucc) (cuts i.succ))
    have hr : pathEval (q i) c = pathEval ((q i).reparam param hp hp0 hp1) c :=
      pathEval_homotopic hc ⟨Path.Homotopy.reparam (q i) param hp hp0 hp1⟩
    rw [pathEval_trans hc, pathEval_congr (q := (q i).reparam param hp hp0 hp1)
      (agree i), ← hr] at he
    exact he.symm
  have hfirst : V 0 = 0 := by
    unfold V
    rw [h0, Path.subpath_self, pathEval_refl hc]
  have hlast : V (Fin.last n) = pathEval p c := by
    unfold V
    rw [h1, Path.subpath_zero_one, pathEval_cast]
  have h := (Fin.sum_univ_succ V).symm.trans (Fin.sum_univ_castSucc V)
  simp only [hfirst, zero_add, step, Finset.sum_add_distrib, hlast] at h
  exact (add_left_cancel h).symm

end SectionConjecture.LogBound.PlaneAnchor.Clock
