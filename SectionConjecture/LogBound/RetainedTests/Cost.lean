import SectionConjecture.LogBound.Flags.Holes
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.EnergyBoundsProofs

/-!
# Converting the two-hole energy to raw units

Appendix A, Proposition A.1 (`prop:ucal`) and erratum A-1, step 1.
Use [A, Lemma H.9] through the pinned H6Bound.holds. The
variation estimate of [A, Theorem G.12] is a separate input.
-/

namespace SectionConjecture.LogBound.RetainedTests

noncomputable section

open OAI.NumberTheory.Transcendence
open PeriodBounds SurfaceMetric Arena Schanuel.Circuit Schanuel.CAT
open Filter Topology TopologicalSpace Metric
open scoped UpperHalfPlane
open Flags Holes

namespace Hole

/-- Two disks per sheet. The native error exp(−k), in raw
units, costs at most 4 exp(−k/2) per sheet. Hence D−1/4 can
serve as the effective growth exponent in the old allowance. -/
def constants (area D : ℝ) (ha : 0 ≤ area) : Holes.Constants where
  area := area
  count := 2
  factor := 2
  growth := D - 1 / 4
  area_nonneg := ha
  factor_nonneg := by norm_num

variable {k C D e a : ℝ}

/-- All sufficiently large depths can be fixed simultaneously
for all sufficiently large scales and all fields in H.9. -/
theorem depth (C : ℝ) : ∀ᶠ D in atTop, ∀ᶠ k in atTop, H6 C D k :=
  @H6Bound.estimate H6Bound.holds C

/-- Convert the exponentially small hole term of [A] from
native to raw squared distances without a bound on the degree. -/
theorem term (ha : 0 ≤ a) (D : ℝ) (hk : 0 ≤ k) :
    k ^ 2 / 2 * Real.exp (-k) ≤ 2 * extra (constants a D ha) D k := by
  have he := Real.pow_div_factorial_le_exp (k / 2) (by positivity) 2
  norm_num at he
  calc
    _ ≤ 4 * Real.exp (k / 2) * Real.exp (-k) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    _ = _ := by
      simp only [extra, constants, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
      push_cast
      ring_nf

/-- Book the actual native upstairs fee F, with J the price
of the original field downstairs. -/
def record {n : ℕ} (hn : 0 < n) (a J F k : ℝ) : FieldEnergy where
  degree := n
  deg_pos := hn
  disks := 2 * n
  area := a
  original := J
  modified := k ^ 2 / 2 * F

/-- A bound on the native fee divided by the degree gives
the required estimate before division in the raw units. -/
theorem estimate (ha : 0 ≤ a) (D : ℝ) (hk : 0 ≤ k) {n : ℕ}
    (hn : 0 < n) {s J F : ℝ} (hs : s ≤ a)
    (hv : J ≤ e * (Real.log k / k) * s)
    (hF : F / n ≤ J + Real.exp (-k)) :
    (record hn s J F k).Estimate (constants a D ha) D k e := by
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨hs, le_rfl, hv, fun δ hδ => ?_⟩
  simp only [record, Nat.cast_mul, Nat.cast_ofNat]
  apply le_add_of_le_of_nonneg _ hδ.le
  calc
    _ ≤ k ^ 2 / 2 * ((J + Real.exp (-k)) * n) :=
      mul_le_mul_of_nonneg_left ((div_le_iff₀ hp).mp hF) (by positivity)
    _ = n * (k ^ 2 / 2 * J) + n * (k ^ 2 / 2 * Real.exp (-k)) := by ring
    _ ≤ n * (k ^ 2 / 2 * J) + n * (2 * extra (constants a D ha) D k) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (term ha D hk) hp.le)
    _ = _ := by ring

/-- At scales larger than one, dividing the raw energy by
k log k / 2 gives precisely the normalized tab times k / log k. -/
theorem normalized {n : ℕ} (hn : 0 < n) (s J F : ℝ) (hk : 1 < k) :
    (record hn s J F k).error k = (k / Real.log k) * (F / n) := by
  have hp := zero_lt_one.trans hk
  have hl := Real.log_pos hk
  unfold FieldEnergy.error record
  dsimp
  field_simp

end Hole

end
end SectionConjecture.LogBound.RetainedTests
