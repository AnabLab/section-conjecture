import SectionConjecture.LogBound.PlaneAnchor.SignedSquare

/-!
# A sweep of the Fermat square along the two access segments

First move h from zero to one while the radius stays one. Then
decrease the radius at h = 1. There is no intervening choice of
loop on the intermediate fibre.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.PlaneAnchor.Fermat

open scoped unitInterval

/-- Two positive-axis segments, including the junction. -/
structure Access (b : ℝ) where
  height : C(I, ℝ)
  scale : C(I, ℝ)
  src : height 0 = 0 ∧ scale 0 = 1
  dst : height 1 = 1 ∧ scale 1 = b
  good : ∀ t, 0 ≤ height t ∧ 0 < scale t ∧ (scale t = 1 ∨ height t = 1)

theorem access {b : ℝ} (hb : 0 < b) : Nonempty (Access b) := by
  let h : C(I, ℝ) := ⟨fun t => min (2 * (t : ℝ)) 1, by fun_prop⟩
  let k : C(I, ℝ) := ⟨fun t => max (2 * (t : ℝ) - 1) 0, by fun_prop⟩
  let l : C(I, ℝ) := ⟨fun t => 1 - k t + k t * b, by fun_prop⟩
  refine ⟨⟨h, l, by norm_num [l, k, h], by norm_num [l, k, h], fun t => ?_⟩⟩
  have ht : 0 ≤ h t := le_min (mul_nonneg (by norm_num) t.2.1) zero_le_one
  have hor : l t = 1 ∨ h t = 1 := by
    rcases le_total (2 * (t : ℝ)) 1 with ha | ha
    · have hz : k t = 0 := max_eq_right (sub_nonpos.mpr ha)
      left
      change 1 - k t + k t * b = 1
      rw [hz]
      ring
    · exact Or.inr (min_eq_right ha)
  have hk : k t ≤ 1 := max_le (by linarith [t.2.2]) zero_le_one
  refine ⟨ht, ?_, hor⟩
  change 0 < 1 - k t + k t * b
  rcases (show 0 ≤ k t from le_max_right _ _).eq_or_lt with h' | h'
  · rw [← h']; norm_num
  exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hk) (mul_pos h' hb)

namespace TracedSquare

variable {d : ℕ} [NeZero d] (Q : TracedSquare d)

/-- Coordinate pair at the angle of the original square. -/
def xy (h b : ℝ) (t : I) : ℂ × ℂ :=
  (Q.R h (b * Real.sin (2 * Real.pi * Q.α t)), Q.R h (b * Real.cos (2 * Real.pi * Q.α t)))

theorem on_curve (h b : ℝ) (hh : 0 ≤ h) (t : I) :
    deform d (rot d * h) (Q.xy h b t).1 + deform d (rot d * h) (Q.xy h b t).2 =
      ((b ^ 2 : ℝ) : ℂ) := by
  unfold xy
  simp only [Q.eqn h _ hh, ← Complex.ofReal_pow, ← Complex.ofReal_add]
  congr 1
  rw [mul_pow, mul_pow, ← mul_add, Real.sin_sq_add_cos_sq, mul_one]

theorem closed (h b : ℝ) : Q.xy h b 1 = Q.xy h b 0 := by
  simp [xy, Q.start, Q.finish]

theorem begin_square (t : I) :
    Q.xy 0 1 t = ((FermatGraph.square d 0 0) t).val := by
  simp only [xy, one_mul, Q.initial]

theorem continuous_xy {b : ℝ} (L : Access b) :
    Continuous (fun t : I × I => Q.xy (L.height t.1) (L.scale t.1) t.2) := by
  have lift (v : I × I → ℝ) (hv : Continuous v) :
      Continuous (fun t => Q.R (L.height t.1) (v t)) :=
    Q.cont.comp_continuous ((L.height.continuous.comp continuous_fst).prodMk hv)
      fun t => ⟨(L.good t.1).1, trivial⟩
  unfold xy
  exact (lift _ (by fun_prop)).prodMk (lift _ (by fun_prop))

end TracedSquare
end SectionConjecture.LogBound.PlaneAnchor.Fermat
