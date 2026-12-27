import SectionConjecture.LogBound.OperandCosts.Charges
import SectionConjecture.LogBound.ScalarGates.TimeCost
import SectionConjecture.LogBound.ScalarGates.Stored

/-!
# Slopes for the individual terminal operations

Trchoice 65–107 and trmean 190–222. Keep each endpoint contribution on its own
axis. In the lead test the time coordinate cannot use the ramp allowance.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.OperandCosts

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith ScalarGates
open OAI.NumberTheory.Transcendence.LocalEstimates.Facet (Rate rate_infinity)
open FullRows
open scoped BigOperators

variable {L K : Type} [Field K] [NumberField K]
variable {e : L → ℕ+} {g g' X Y v w S : ℝ}

/-- Use a computed upper bound for the slope on this axis. -/
theorem AxisCharge.of_le (h : AxisCharge g X Y w S) (hv : v ≤ w) :
    AxisCharge g X Y v S := by
  obtain ⟨d, hd, a⟩ := h
  exact ⟨d, hd, a.pos, (add_le_add hv le_rfl).trans a.slope, a.depth⟩

/-- Two operations can be priced separately before merging their budgets.
The endpoint scales need not coincide. -/
theorem AxisCharge.merge {u z : GrowthBudget K e} {l : L}
    (hu : AxisCharge g X Y (u.slope l) S) (hz : AxisCharge g' X Y (z.slope l) S)
    (hg : 0 ≤ g) (hg' : 0 ≤ g') (hX : 0 ≤ X) :
    AxisCharge (g + g') X Y ((u.merge z).slope l) S := by
  obtain ⟨a, ha, p⟩ := hu
  obtain ⟨d, hd, q⟩ := hz
  have ha₀ := zero_le_one.trans ha
  have hd₀ := zero_le_one.trans hd
  refine ⟨a + d, ha.trans (le_add_of_nonneg_right hd₀), ?_, ?_, ?_⟩
  · rw [add_mul]
    exact add_pos p.pos q.pos
  · have h₁ := mul_nonneg hg (mul_nonneg hd₀ hX)
    have h₂ := mul_nonneg hg' (mul_nonneg ha₀ hX)
    linarith only [slope_merge_le u z l, p.slope, q.slope, h₁, h₂]
  · rw [add_mul, add_mul]
    exact add_le_add p.depth q.depth

/-- A pure transport between constant centres contributes no slope. -/
theorem pureBudget_slope_eq_zero (e : L → ℕ+) (N D : ℕ) [NeZero N] (a b : Kˣ) (l : L) :
    (pureBudget K e N D a b).slope l = 0 := by
  simp [GrowthBudget.slope, pureBudget]

variable [DecidableEq L]

/-- At the middle centre, only time sees the root order and the centre height. -/
theorem pureMidBudget_slope_le (e : L → ℕ+) (N D : ℕ) (t : L) (θ ρ : K) (l : L) :
    (pureMidBudget K e N D t θ ρ).slope l ≤
      (Pi.single t (10 * (1 + Real.log N) + 2 * height (1 + θ)) : L → ℝ) l := by
  by_cases hl : l = t
  · subst l
    rw [Pi.single_eq_same]
    exact (rate_pureMidBudget_h e N D t θ ρ).total
  · simp [GrowthBudget.slope, pureMidBudget_h_ne e N D hl θ ρ, Pi.single_eq_of_ne hl]

/-- The variable centre pays one archimedean unit at its own coordinate. -/
theorem pureVarBudget_slope_le (e : L → ℕ+) (N D : ℕ) (c : Kˣ) (a : L) (j : ℤ)
    (hj : 0 ≤ j) (l : L) :
    (pureVarBudget K e N D c a j hj).slope l ≤ (Pi.single a 1 : L → ℝ) l := by
  have hl : 0 ≤ (Pi.single a 1 : L → ℝ) l :=
    by by_cases h : l = a <;> simp [h]
  simpa only [GrowthBudget.slope, pureVarBudget, Pi.smul_apply, smul_eq_mul, one_mul,
    mul_comm] using ((rate_infinity K).scale hl).total

/-- The ramp price on one axis uses the root rate just there, plus one unit
for each endpoint located on this axis. -/
theorem rampBudget_slope_le {N : ℕ} [NeZero N] (e : L → ℕ+)
    (ρ : (v : Option Nat.Primes) → (K →+* completedAt v) → L → ℝ)
    (hρ₀ : ∀ v σ, 0 ≤ ρ v σ) (hρs : ∀ l, Summable fun v => 𝔼 σ, ρ v σ l)
    (A : Type) [Fintype A] (D : ℕ) (a b : L) (ka kb : ℤ) (ha : 0 ≤ ka) (hb : 0 ≤ kb)
    (l : L) {R : ℝ} (hR : Rate K (fun v σ => ρ v σ l) R) :
    (rampBudget (N := N) K e ρ hρ₀ hρs A D a b ka kb ha hb).slope l ≤
      R + ((Pi.single a 1 + Pi.single b 1 : L → ℝ) l) := by
  have hp : (0 : L → ℝ) ≤ Pi.single a 1 + Pi.single b 1 :=
    add_nonneg (Pi.single_nonneg.mpr zero_le_one) (Pi.single_nonneg.mpr zero_le_one)
  simpa only [GrowthBudget.slope, rampBudget, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, one_mul, mul_comm] using (hR.add ((rate_infinity K).scale (hp l))).total

end SectionConjecture.LogBound.OperandCosts
