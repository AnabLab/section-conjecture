import SectionConjecture.LogBound.PlaneAnchor.SquareRead
import SectionConjecture.LogBound.PlaneAnchor.SquareRank
import Mathlib.Algebra.Module.LinearMap.Rat
import OAI.NumberTheory.Transcendence.Geo.Betti.Scalar

/-!
# The projective rank from the affine Fermat squares

Use the two affine charts of the same projective fibre. On the
first the simultaneous rotation acts diagonally. On the second it
rotates only the first coordinate, in the opposite orientation.
Restriction to that chart detects its trace, which therefore vanishes.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.FermatGraph

open OAI.NumberTheory.Transcendence Betti

variable {d : ℕ} [NeZero d] {X : Type} [TopologicalSpace X]

private theorem square_mod (v : cohom ℚ (Curve d) 1) (i j : ℕ) :
    loopValue (square d i j) v = loopValue (square d (i % d) (j % d)) v := by
  have id : rot d 0 0 = ContinuousMap.id _ := by
    ext z <;> simp [rot]
  simpa only [id, pull_id, Cx.Hom.id_H, AddMonoidHom.id_apply, Nat.add_zero]
    using square_shift d v i j 0 0

private theorem trace_x (v : cohom ℚ (Curve d) 1) :
    (∑ k : ZMod d, (pull ℚ (rot d k.val 0)).H 1 v) = 0 := by
  apply detect d
  intro i j
  rw [map_sum]
  simp_rw [square_shift, Nat.add_zero]
  let f := fun k : ZMod d => loopValue (square d k.val (j % d)) v
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addLeft (i : ZMod d)) f |>.trans
    ((square_lines d v).2 (j % d)))
  apply Finset.sum_congr rfl
  intro k _
  simp only [f, Equiv.coe_addLeft, ZMod.val_add, ZMod.val_natCast, Nat.mod_add_mod]

private theorem through {Y : Type} [TopologicalSpace Y]
    (j : C(Y, X)) (r : C(X, X)) (a : C(Y, Y))
    (e : r.comp j = j.comp a) (v : cohom ℚ X 1) :
    (pull ℚ j).H 1 ((pull ℚ r).H 1 v) = (pull ℚ a).H 1 ((pull ℚ j).H 1 v) := by
  have h := congrArg (fun f => (pull ℚ f).H 1 v) e
  simpa only [pull_comp, Cx.Hom.comp_H, AddMonoidHom.comp_apply] using h

/-- Bound the complete fibre using its two affine charts. The rotation
on the complete curve is required to commute with both embeddings. -/
theorem projective_rank [FiniteDimensional ℚ (cohom ℚ X 1)]
    (hd : 3 ≤ d) (j u : C(Curve d, X)) (r : ZMod d → C(X, X))
    (hj : Function.Injective ((pull ℚ j).H 1))
    (hu : Function.Injective ((pull ℚ u).H 1))
    (e : ∀ i, (r i).comp j = j.comp (rot d i.val i.val))
    (h : ∀ i, (r i).comp u = u.comp (rot d (-i).val 0)) :
    Module.finrank ℚ (cohom ℚ X 1) ≤ (d - 1) * (d - 2) := by
  let L : cohom ℚ X 1 →ₗ[ℚ] ZMod d → ZMod d → ℚ :=
    LinearMap.pi fun i => LinearMap.pi fun k =>
      ((loopValue (square d i.val k.val)).comp ((pull ℚ j).H 1)).toRatLinearMap
  refine square_rank hd L ?_ (fun v i => (square_lines d ((pull ℚ j).H 1 v)).1 i.val)
    (fun v k => (square_lines d ((pull ℚ j).H 1 v)).2 k.val) ?_
  · apply (injective_iff_map_eq_zero L).mpr
    intro v hv
    apply hj
    rw [map_zero]
    apply detect d
    intro i k
    rw [square_mod]
    have hh := congrFun (congrFun hv (i : ZMod d)) (k : ZMod d)
    change loopValue (square d (i : ZMod d).val (k : ZMod d).val) _ = 0 at hh
    rwa [ZMod.val_natCast, ZMod.val_natCast] at hh
  · intro v k
    have tr : (∑ i, (pull ℚ (r i)).H 1 v) = 0 := by
      apply hu
      rw [map_sum, map_zero]
      simp_rw [through u _ _ (h _) v]
      exact (Equiv.sum_comp (Equiv.neg (ZMod d))
        (fun i : ZMod d => (pull ℚ (rot d i.val 0)).H 1 ((pull ℚ u).H 1 v))).trans (trace_x _)
    have t := congrArg (fun w => loopValue (square d 0 k.val) ((pull ℚ j).H 1 w)) tr
    simp only [map_sum, map_zero, through j _ _ (e _) v, square_shift, zero_add,
      Nat.mod_eq_of_lt (ZMod.val_lt _)] at t
    change (∑ i : ZMod d, loopValue (square d i.val (k + i).val) ((pull ℚ j).H 1 v)) = 0
    refine Eq.trans ?_ t
    apply Finset.sum_congr rfl
    intro i _
    rw [ZMod.val_add]

end SectionConjecture.LogBound.PlaneAnchor.FermatGraph
