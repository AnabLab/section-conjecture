import SectionConjecture.LogBound.IntegralGerms.Coefficients
import OAI.NumberTheory.Transcendence.PadicSchanuel.Radicals.Evaluation

/-!
# The marked radicals and the truncation error at the receiving place

Lemma 21.5 (`lem:fixD`), [S] lines 9570–9590. Use the evaluation of
the product over the sheets from [S]. The resulting error is uniform in
the Taylor degree, both for a frame and for its inverse. Convergence is
measured at v throughout.
-/

namespace SectionConjecture.LogBound.IntegralGerms

noncomputable section

open PowerSeries Filter Topology
open OAI.NumberTheory.Transcendence.PadicSchanuel.Radicals

variable {v : AbsoluteValue ℂ ℝ} (hv : IsNonarchimedean v)

include hv in
/-- A geometric bound for each term gives the same bound on the entire
remaining sum, including the last retained Taylor degree. -/
theorem geometric_tail {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1) {f : ℕ → ℂ} {x : ℂ}
    (h : ∀ k, v (f k) ≤ c ^ k)
    (hl : Tendsto (fun m => v ((∑ k ∈ Finset.range m, f k) - x)) atTop (𝓝 0)) (n : ℕ) :
    v ((∑ k ∈ Finset.range n, f k) - x) ≤ c ^ n := by
  have ht := (tendsto_const_nhds (x := c ^ n)).max hl
  rw [max_eq_left (pow_nonneg hc _)] at ht
  apply ge_of_tendsto ht
  filter_upwards [eventually_gt_atTop n] with m hm
  have hs : v (∑ k ∈ Finset.Ico n m, f k) ≤ c ^ n := by
    obtain ⟨k,hk,he⟩ := hv.finset_image_add_of_nonempty f (Finset.nonempty_Ico.mpr hm)
    exact he.trans ((h k).trans (pow_le_pow_of_le_one hc hc' (Finset.mem_Ico.mp hk).1))
  rw [← Finset.sum_range_add_sum_Ico f hm.le]
  exact (show v ((∑ k ∈ Finset.range n, f k) - x) =
      v (-(∑ k ∈ Finset.Ico n m, f k) +
        ((∑ k ∈ Finset.range n, f k) + (∑ k ∈ Finset.Ico n m, f k) - x)) from
    congrArg v (by abel)).le.trans
      ((hv _ _).trans (max_le_max (by rwa [v.map_neg]) le_rfl))

variable {N : ℕ} [NeZero N] {ζ z : ℂ} {t : ℂ⟦X⟧}

/-- The hypotheses on one marked sheet in [S]'s
`Radicals.eval_cyclicRadicalProduct`. -/
structure Sheets (v : AbsoluteValue ℂ ℝ) (N : ℕ) (ζ z : ℂ) (t : ℂ⟦X⟧) where
  w : ZMod N → ℂ⟦X⟧ˣ
  power : ∀ b, (w b).val ^ N = 1 + C (-(ζ ^ (-b).val) * z) * t
  marked : ∀ b, Branch N v (-(ζ ^ (-b).val) * z) (constantCoeff (w b).val)

namespace Sheets

variable (s : Sheets v N ζ z t) (hN : v N = 1) (hζ : v ζ = 1) (hz : v z < 1)
  (ht : constantCoeff t = 1) (hi : t ∈ integral hv)

include hN hζ hz ht hi

/-- The error after summing the first n terms of the expansion in
the marked argument z is at most its value to the power n. -/
theorem tail (j : ZMod N → ℤ) (i n : ℕ) :
    v ((∑ h ∈ Finset.range n,
         coeff h (cyclicRadicalProduct ζ j) * z ^ h * coeff i (t ^ h)) -
       coeff i (∏ b, s.w b ^ j b).val) ≤ v z ^ n := by
  refine geometric_tail hv (v.nonneg _) hz.le (fun k => ?_)
    (eval_cyclicRadicalProduct ζ j ht s.w s.power s.marked i) n
  rw [map_mul, map_mul, map_pow]
  apply (mul_le_of_le_one_right (mul_nonneg (v.nonneg _) (pow_nonneg (v.nonneg _) _))
    (bound hv ((integral hv).pow_mem hi _) _)).trans
  exact mul_le_of_le_one_left (pow_nonneg (v.nonneg _) _) (bound hv (cyclic hv hN hζ j) _)

/-- Integral coefficients for arbitrary powers, allowing negative powers
and individual sheets. -/
theorem product (j : ZMod N → ℤ) : (∏ b, s.w b ^ j b).val ∈ integral hv := by
  intro i
  simpa using s.tail hv hN hζ hz ht hi j i 0

end Sheets

end
end SectionConjecture.LogBound.IntegralGerms
