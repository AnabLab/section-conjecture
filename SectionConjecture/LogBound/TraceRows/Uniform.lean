import SectionConjecture.LogBound.TraceRows.Fixed
import SectionConjecture.LogBound.Scales.Range

/-!
# One trace constant before the arithmetic list

Lemma 22.4, trmean 316–323. Use K = Ck and L = c₀ k^σ. The thresholds
of the trace estimate can be met before σ, the division order, the bound
on the family or the cloud index are chosen.
-/

namespace SectionConjecture.LogBound.TraceRows

noncomputable section

open Filter

variable {g : ℕ} (r : Region g)

/-- The bound on the positive part of the difference of the two means,
with a common constant for all retained exponents and all division orders. -/
def Region.Uniform (B : Scales.Band) (k C c₀ A : ℝ) : Prop :=
  ∀ a σ : ℝ, B.admits a σ → ∀ m : ℕ, 1 ≤ m → ∀ M > 0,
    r.Controls m (C * k) (c₀ * k ^ σ) M A

/-- The lower bound for σ in the whole admitted band is enough to fix
a common start. -/
theorem Region.uniform (B : Scales.Band) {C c₀ : ℝ} (hC : 0 < C) (hc : 0 < c₀) :
    ∃ A > 0, ∀ᶠ k : ℝ in atTop, r.Uniform B k C c₀ A := by
  obtain ⟨A, K₀, L₀, hA, _, _, hr⟩ := r.constants
  have ht : Tendsto (fun k : ℝ => C * k) atTop atTop := tendsto_id.const_mul_atTop hC
  have hl : Tendsto (fun k : ℝ => c₀ * k ^ ((7 : ℝ) / 10)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : 0 < (7 : ℝ) / 10)).const_mul_atTop hc
  refine ⟨A, hA, ?_⟩
  filter_upwards [ht.eventually_ge_atTop K₀, hl.eventually_ge_atTop L₀,
    eventually_ge_atTop (1 : ℝ)] with k hk hl h1
  intro a σ ha
  exact hr _ hk _ (hl.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le h1 (B.admitted_common ha).floor.le) hc.le))

end
end SectionConjecture.LogBound.TraceRows
