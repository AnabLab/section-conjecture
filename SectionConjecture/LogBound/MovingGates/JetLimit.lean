import SectionConjecture.LogBound.MovingGates.BoundaryJet
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Passing to the limit of the homogeneous expansion

Trperiod 832–848. In each displaced degree a single geometric
estimate dominates every homogeneous cutoff. Coefficients of
the time series stabilize, so absolute Taylor sums pass through
the limit in the completed field.
-/

namespace SectionConjecture.LogBound.MovingGates.Radial.Jet

noncomputable section

open OAI.NumberTheory.Transcendence Arith PeriodBounds Filter Finset
open scoped Topology

variable {θ : qbar} {v : Emb qbar} {R : ℕ}

/-- Preservation of the full constant jet under bounded approximation. -/
theorem Constant.limit (hv : v.base ≠ none) (ht : v.abv θ < 1)
    {f : ℕ → PowerSeries qbar} {g : PowerSeries qbar}
    {y : ℕ → completedAt v.base} {z : completedAt v.base}
    (h : ∀ n, Constant θ v.cHom R (f n) (y n))
    (hb : ∀ n i, v.abv (PowerSeries.coeff i (f n)) ≤ 1)
    (hc : ∀ i n, i ≤ n → PowerSeries.coeff i (f n) = PowerSeries.coeff i g)
    (hy : Tendsto y atTop (𝓝 z)) :
    Constant θ v.cHom R g z := by
  intro j hj
  let b := fun i : ℕ => v.abv θ ^ (i - j)
  have hs : Summable b := by
    rw [← summable_nat_add_iff j]
    simpa only [b, Nat.add_sub_cancel] using summable_geometric_of_lt_one (v.abv.nonneg θ) ht
  have hu (n i : ℕ) : ‖piece θ v.cHom (f n) j i‖ ≤ b i := by
    have ha := (Emb.isIntegral_iff _).mp (isIntegral_natCast (i.choose j)) v hv
    rw [piece, v.norm_cHom, map_mul]
    apply (mul_le_of_le_one_right (v.abv.nonneg _) (hb n i)).trans
    rw [term, map_mul, map_pow]
    exact mul_le_of_le_one_left (pow_nonneg (v.abv.nonneg _) _) ha
  have hd : Summable (fun i => ‖piece θ v.cHom g j i‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => ?_) hs
    simpa only [piece, hc i i le_rfl] using hu i i
  refine ⟨?_, hd⟩
  have he : Tendsto (fun n => ∑' i, piece θ v.cHom (f n) j i) atTop
      (𝓝 (∑' i, piece θ v.cHom g j i)) := by
    refine tendsto_tsum_of_dominated_convergence hs (fun i => ?_) (Eventually.of_forall hu)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop i] with n hin
    simp only [piece, hc i n hin]
  have hu' : Tendsto (fun n => ∑' i, piece θ v.cHom (f n) j i) atTop
      (𝓝 (if j = 0 then z else 0)) := by
    simp_rw [fun n => (h n j hj).1.tsum_eq]
    by_cases h0 : j = 0
    · simpa [h0] using hy
    · simp [h0]
  rw [← tendsto_nhds_unique he hu']
  exact hd.of_norm.hasSum

end
end SectionConjecture.LogBound.MovingGates.Radial.Jet
