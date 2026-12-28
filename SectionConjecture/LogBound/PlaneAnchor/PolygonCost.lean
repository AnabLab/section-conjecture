import SectionConjecture.LogBound.PlaneAnchor.ShortLifts
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Subpath

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Comb

open OAI.NumberTheory.Transcendence.Betti
open scoped unitInterval

/-- Control a lifted polygon by its seven forward legs and the two
reversed access legs, including nonclosed lifts. -/
theorem polygon_cost {E : Type} [TopologicalSpace E] {x y : E} (q : Path x y)
    (a : E → ℂ) (l : Fin 7 → I → ℂ)
    (out : ∀ (k : Fin 7) (t u : I), 9 * (t : ℝ) = k.val + (u : ℝ) → a (q t) = l k u)
    (back : ∀ (k : Fin 2) (t u : I), 9 * (t : ℝ) = 9 - (k.val + (u : ℝ)) →
      a (q t) = l (Fin.castLE (by decide) k) u)
    {z : (cochain ℂ E).E 1} (hz : (cochain ℂ E).Cycle z) {R : ℝ}
    (single : ∀ k, ∀ {p r : E} (u : Path p r), (∀ t, a (u t) = l k t) →
      ‖pathEval u z‖ ≤ R) :
    ‖pathEval q z‖ ≤ 9 * R := by
  let cut (j : Fin 10) : I := ⟨(j.val : ℝ) / 9, by
    have hj : (j.val : ℝ) ≤ 9 := by exact_mod_cast (show j.val ≤ 9 by omega)
    exact ⟨by positivity, (div_le_iff₀ (by norm_num)).2 (by simpa using hj)⟩⟩
  let leg (j : Fin 9) := q.subpath (cut j.castSucc) (cut j.succ)
  have leg_bound (j : Fin 9) : ‖pathEval (leg j) z‖ ≤ R := by
    by_cases hj : j.val < 7
    · refine single ⟨j.val, hj⟩ (leg j) (fun u ↦ out ⟨j.val, hj⟩ _ u ?_)
      simp only [Set.Icc.coe_convexComb, cut, Fin.val_castSucc, Fin.val_succ,
        Nat.cast_add, Nat.cast_one]
      ring
    · -- The final two legs are read in reverse order and orientation.
      let k : Fin 2 := ⟨8 - j.val, by omega⟩
      have hk_nat : k.val + j.val = 8 := by
        dsimp only [k]
        omega
      have hk : (k.val : ℝ) + (j.val : ℝ) = 8 := by exact_mod_cast hk_nat
      have h := single (Fin.castLE (by decide) k) (q.subpath (cut j.succ) (cut j.castSucc))
        (fun u ↦ back k _ u (by
          simp only [Set.Icc.coe_convexComb, cut, Fin.val_castSucc, Fin.val_succ,
            Nat.cast_add, Nat.cast_one]
          linear_combination hk))
      rw [← Path.symm_subpath q (cut j.castSucc) (cut j.succ), pathEval_symm hz, norm_neg] at h
      exact h
  -- The initial subpaths give partial sums of the cocycle evaluations.
  let V (j : Fin 10) := pathEval (q.subpath 0 (cut j)) z
  have step (j : Fin 9) : V j.succ = V j.castSucc + pathEval (leg j) z := by
    have h := pathEval_homotopic hz
      (Path.Homotopic.subpath_trans_subpath q 0 (cut j.castSucc) (cut j.succ))
    rw [pathEval_trans hz] at h
    exact h.symm
  have first : V 0 = 0 := by
    have h : cut 0 = 0 := by
      ext
      norm_num [cut]
    unfold V
    rw [h, Path.subpath_self, pathEval_refl hz]
  have last : V (Fin.last 9) = pathEval q z := by
    have h : cut (Fin.last 9) = 1 := by
      ext
      norm_num [cut]
    unfold V
    rw [h, Path.subpath_zero_one, pathEval_cast]
  have add_legs : pathEval q z = ∑ j : Fin 9, pathEval (leg j) z := by
    have h := (Fin.sum_univ_succ V).symm.trans (Fin.sum_univ_castSucc V)
    simp only [first, zero_add, step, Finset.sum_add_distrib, last] at h
    exact (add_left_cancel h).symm
  rw [add_legs]
  calc
    ‖∑ j : Fin 9, pathEval (leg j) z‖ ≤ ∑ j : Fin 9, ‖pathEval (leg j) z‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin 9, R := Finset.sum_le_sum (fun j _ ↦ leg_bound j)
    _ = 9 * R := by simp

end SectionConjecture.LogBound.PlaneAnchor.Comb
