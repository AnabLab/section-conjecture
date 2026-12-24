import SectionConjecture.LogBound.TraceRows.Fixed
import SectionConjecture.LogBound.CostedLists.Envelope

/-!
# Constants for the trace estimate before sampling

Lemma 22.4 (`lem:fixed5`) uses an angular depth linear in k
and an open set of depth at least a constant times k to the power s.
-/

namespace SectionConjecture.LogBound.ScoredTrace

noncomputable section

open Filter Topology TraceRows Scales CostedLists
variable {g : ℕ} (r : Region g) {u c : ℝ}

/-- Uniform form of Theorem 22.3 for (12.2). The two lower
bounds can be fixed independently of the upper bound on K.
The starting scale works on the full closed range of exponents. -/
theorem uniform (hu : 0 < u) (hc : 0 < c) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ k : ℝ in atTop, ∀ B : Band, ∀ a s, B.admits a s →
      ∀ K ≥ u * k, ∀ L ≥ c * k ^ s, ∀ m : ℕ, 1 ≤ m →
      ∀ M > 0, r.Controls m K L M A := by
  obtain ⟨A, K₀, L₀, hA, _, _, ht⟩ := r.constants
  refine ⟨A, hA, ?_⟩
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (K₀ / u),
    (tendsto_rpow_atTop (by norm_num : 0 < (7 / 10 : ℝ))).eventually_ge_atTop (L₀ / c)]
    with k hk hu' hc'
  intro B a s h K hK L hL
  have hs := (B.admitted_common h).floor
  have hK₀ := ((div_le_iff₀' hu).mp hu').trans hK
  have hL₀ := ((div_le_iff₀' hc).mp hc').trans
    ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hk hs.le) hc.le).trans hL)
  exact ht K hK₀ L hL₀

/-- Put the trace coefficient into the scalar budget. The
window factor is charged only once, including when the list
itself varies with k. There is no factor for the size of the
fibre or for exceptional points. -/
theorem scalar {k s Z D M A H : ℝ} (e : Envelope) (hk : 1 ≤ k) (hz : 0 ≤ Z)
    (hw : Z ≤ e.F * (k / k ^ s) ^ 2)
    (h : D * (M * (A / c * (1 + H))) ≤ e.C ^ 2) :
    e.Scalar k s (D * Z * (M * (A / c * (1 + H)))) := by
  refine ⟨Z, e.C, ⟨zero_le_one, e.one, hz, hw, e.nonneg, ?_⟩, ?_⟩
  · exact le_mul_of_one_le_right e.nonneg
      (one_le_pow₀ (le_add_of_nonneg_right (Real.log_nonneg hk)))
  · rw [mul_comm D, mul_assoc]
    exact mul_le_mul_of_nonneg_left h hz

end
end SectionConjecture.LogBound.ScoredTrace
