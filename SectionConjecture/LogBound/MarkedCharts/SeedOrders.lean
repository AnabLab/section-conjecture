import SectionConjecture.LogBound.MarkedCharts.SeedFrames

/-!
# The common root order at odd places

Trmark 189–219. The product of the frame group orders at the bottom
levels is fixed before choosing the upper levels. Increasing any of the
levels introduces only powers of two. The total size bound charges each
seed once, regardless of how often its vertices are visited.
-/

set_option autoImplicit false

noncomputable section
namespace SectionConjecture.LogBound.MarkedCharts.SeedFrames

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds

variable {ι : Type} [Fintype ι] {line : ι → Hall}
    (family : ∀ i, SeedFrames (line i)) (levels : ι → ℕ)

private theorem commonOrder_dvd_prod :
    (commonOrder family levels).val ∣ ∏ i, ((family i).order (levels i)).val :=
  Finset.lcm_dvd fun _i hi => Finset.dvd_prod_of_mem _ hi

/-- The fixed product covering the odd part of the common order. -/
def bottomProduct (b₀ : ℕ) : ℕ+ :=
  ⟨∏ i, ((family i).order b₀).val, Finset.prod_pos fun i _ => ((family i).order b₀).pos⟩

theorem dvd_bottomProduct (b₀ : ℕ) (i : ι) :
    Nat.card (GL (family i).I (ZMod (2 ^ b₀))) ∣ (bottomProduct family b₀).val :=
  Finset.dvd_prod_of_mem (fun j => ((family j).order b₀).val) (Finset.mem_univ i)

local instance : Digit := ⟨2, Nat.prime_two⟩

theorem commonOrder_dvd {b₀ : ℕ} (h₀ : 1 ≤ b₀) (h : ∀ i, b₀ ≤ levels i) :
    (commonOrder family levels).val ∣ (bottomProduct family b₀).val *
      2 ^ (∑ i, (levels i - b₀) * Fintype.card (family i).I ^ 2) := by
  apply (commonOrder_dvd_prod family levels).trans
  change _ ∣ (∏ i, ((family i).order b₀).val) * _
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  apply dvd_of_eq
  exact Finset.prod_congr rfl fun i _ =>
    DipFacts.of_prerequisites.ratio (family i).I h₀ (h i)

theorem commonOrder_le :
    (commonOrder family levels).val ≤
      2 ^ (∑ i, levels i * Fintype.card (family i).I ^ 2) := by
  refine (Nat.le_of_dvd (Finset.prod_pos fun i _ => ((family i).order (levels i)).pos)
    (commonOrder_dvd_prod family levels)).trans ?_
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod fun i _ =>
    DipFacts.of_prerequisites.card (family i).I (levels i)

/-- Witness for the odd-place price, uniform in the choice of upper levels. -/
theorem commonOrder_dvd_two_pow {b₀ : ℕ} (h₀ : 1 ≤ b₀) (h : ∀ i, b₀ ≤ levels i) :
    ∃ a : ℕ, (commonOrder family levels).val ∣ (bottomProduct family b₀).val * 2 ^ a :=
  ⟨_, commonOrder_dvd family levels h₀ h⟩

/-- A bound for the logarithmic root term of the route price. The sum of squared
ranks belongs to the systems fixed before the levels are chosen. -/
theorem log_commonOrder_le {m : ℕ} (hm : ∀ i, levels i ≤ m) :
    Real.log ((commonOrder family levels).val : ℝ) ≤
      (m : ℝ) * (∑ i, (Fintype.card (family i).I : ℝ) ^ 2) * Real.log 2 := by
  have hs : (∑ i, levels i * Fintype.card (family i).I ^ 2) ≤
      m * (∑ i, Fintype.card (family i).I ^ 2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (hm i)
  have h := (commonOrder_le family levels).trans (Nat.pow_le_pow_right (by decide) hs)
  have hp : 0 < ((commonOrder family levels).val : ℝ) :=
    Nat.cast_pos.mpr (commonOrder family levels).pos
  have hlog := Real.log_le_log hp (Nat.cast_le (α := ℝ) |>.mpr h)
  simpa only [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_mul, Nat.cast_sum] using hlog

end SectionConjecture.LogBound.MarkedCharts.SeedFrames
