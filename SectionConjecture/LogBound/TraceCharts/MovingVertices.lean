import SectionConjecture.LogBound.TraceCharts.MovingFamily

/-!
# A common depth for all moving vertices

Trmark 437–466. Start with separation on the zero section by units
of the spread. The first-order bound for the lifted family retains
a margin of twice the line radius at every other hole.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open Real (exp)
open Polynomial

variable {J T : Type} [CommRing T]

/-- At each vertex reserve half the coordinate bound and half the
separation from the other holes for the line displacement. -/
structure VertexBounds (c : J → T) (holes : Finset T) (A L : ℝ) (y : T →+* ℂ) : Prop where
  size : ∀ j, 2 * ‖y (c j)‖ ≤ exp (A * (1 + L))
  sep : ∀ j, ∀ i ∈ holes, i ≠ c j → 2 * exp (-A * (1 + L)) ≤ ‖y (c j - i)‖

namespace EtaleLift

variable {E R : Type} [CommRing E] [CommRing R] [Algebra R[X] T] [Algebra.Etale R[X] T]
  [Finite J] {P : ℝ → (E →+* ℂ) → Prop}

theorem moving_vertices (ev : T →+* R) (he : ev.comp (algebraMap R[X] T) = evalRingHom 0)
    (incl : R →+* E) (hP : Growth P) (c : J → T) (holes : Finset T)
    (clear : ∀ j, ∀ i ∈ holes, i ≠ c j → IsUnit (incl (ev (c j - i)))) :
    ∃ A ≥ (1 : ℝ), ∃ Q : ℝ → (T →+* ℂ) → Prop, Growth Q ∧
      ∀ L ≥ (0 : ℝ), ∀ x, P L x →
        ∃ b : ℂ → T →+* ℂ, b 0 = (x.comp incl).comp ev ∧
          ∀ s : ℂ, ‖s‖ < exp (-A * (1 + L)) →
            (∀ a, b s (algebraMap R[X] T a) = eval₂ (x.comp incl) s a) ∧
            (∀ t, AnalyticAt ℂ (fun z => b z t) s) ∧ Q L (b s) ∧ VertexBounds c holes A L (b s) := by
  classical
  let I := {p : J × ↥holes // p.2.val ≠ c p.1}
  let f : I → T := fun p => c p.val.1 - p.val.2.val
  obtain ⟨D, hD, hsep⟩ := hP.separated (fun p => incl (ev (f p)))
    (fun p => clear _ _ p.val.2.property p.property)
  obtain ⟨B, hB, Q, hQ, h⟩ := moving_family ev he incl hP (Set.finite_range f).toFinset
  obtain ⟨C, hC, hsize⟩ := hQ.finite c
  let A := B + D + C + 2
  refine ⟨A, by unfold A; linarith, Q, hQ, fun L hL x hx => ?_⟩
  obtain ⟨b, hb, hb'⟩ := h L hL x hx
  refine ⟨b, hb, fun s hs => ?_⟩
  have hs' := hs.trans_le (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (show -A ≤ -B by unfold A; linarith) (by positivity)))
  obtain ⟨ha, ht, hq, hmove⟩ := hb' s hs'
  refine ⟨ha, ht, hq, ⟨fun j => ?_, fun j i hi hne => ?_⟩⟩
  · exact (mul_le_mul_of_nonneg_left (hsize L hL _ hq j) (by norm_num)).trans
      (depth_slack hL (by unfold A; linarith))
  · let p : I := ⟨(j, ⟨i, hi⟩), hne⟩
    have hbound : 2 * ‖b s (f p) - x (incl (ev (f p)))‖ ≤ exp (-D * (1 + L)) := by
      apply le_trans (mul_le_mul_of_nonneg_left ((hmove (f p)
        ((Set.Finite.mem_toFinset _).mpr (Set.mem_range_self p))).trans
        (mul_le_mul_of_nonneg_right hs.le (Real.exp_pos _).le)) (by norm_num))
      rw [← Real.exp_add, ← add_mul]
      exact depth_slack hL (by unfold A; linarith)
    have hsml := depth_slack hL (show -A + 1 ≤ -(D + 1) by unfold A; linarith)
    have hsml' := depth_slack hL (show -(D + 1) + 1 ≤ -D by linarith)
    change 2 * exp (-A * (1 + L)) ≤ ‖b s (f p)‖
    have hd := norm_sub_norm_le (x (incl (ev (f p)))) (b s (f p))
    rw [norm_sub_rev] at hd
    linarith only [hsml, hsml', hbound, hsep L hL x hx p, hd]

end EtaleLift
end SectionConjecture.LogBound.TraceCharts
