import SectionConjecture.LogBound.MarkedCatalogue.MergedBudgets
import SectionConjecture.LogBound.PriceBounds.LocalTransport
import SectionConjecture.LogBound.ScalarGates.Stored
import SectionConjecture.LogBound.ScalarGates.TimeCost

/-!
# Terminal pole allowances at the chosen depths

A ramp gate and its inverse have poles at the two endpoint variables.
A pure transport may also have a Taylor pole at the time variable.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.OperandCosts

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith PriceBounds ScalarGates
open scoped BigOperators

variable {L : Type} [Fintype L] {e : L → ℕ+}

private theorem depth_single_coord [DecidableEq L] (S : L → ℝ) (a : L) (u : ℤ) :
    depth e S (Pi.single a u) = (S a / (e a : ℕ)) * (u : ℝ) := by
  rw [depth, Finset.sum_eq_single a]
  · simp
  · intro l _ hl
    simp [Pi.single_eq_of_ne hl]
  · simp

variable {K : Type} [Field K] [NumberField K]

/-- The pit of a ramp gate and its inverse uses the two endpoint depths. The shifts are
divided by their respective root orders. This applies to both `constBudget` and `pertBudget`,
which use `rampBudget` with different slope arrays. See trchoice 65–85, trmean 190–222
and Addendum Proposition 44. -/
theorem rampBudget_pit_le [DecidableEq L] {N : ℕ} [NeZero N] (S : L → ℝ)
    (ρ : (v : Option Nat.Primes) → (K →+* completedAt v) → L → ℝ)
    (hρ₀ : ∀ v σ, 0 ≤ ρ v σ) (hρs : ∀ a, Summable fun v => 𝔼 σ, ρ v σ a)
    (A : Type) [Fintype A] (D : ℕ) (a b : L) (ka kb : ℤ) (hka : 0 ≤ ka) (hkb : 0 ≤ kb)
    {k M : ℝ} (ha : S a ≤ k) (hb : S b ≤ k) (hk : 0 ≤ k)
    (hshifts : (N * ka : ℝ) / (e a : ℕ) + (N * kb : ℝ) / (e b : ℕ) ≤ M) :
    (rampBudget (N := N) K e ρ hρ₀ hρs A D a b ka kb hka hkb).pit S ≤
      (M + 4 * (D : ℝ)) * k := by
  have hpart (l : L) (u : ℤ) :
      depth e S (Pi.single l ((N : ℤ) * u + 2 * ((D : ℤ) * (e l : ℤ)))) =
        S l * ((N * u : ℝ) / (e l : ℕ) + 2 * (D : ℝ)) := by
    rw [depth_single_coord]
    push_cast
    have he : ((e l : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [he]
  simp only [GrowthBudget.pit, rampBudget]
  rw [depth_add_right, hpart a ka, hpart b kb]
  have hka' : (0 : ℝ) ≤ ka := Int.cast_nonneg hka
  have hkb' : (0 : ℝ) ≤ kb := Int.cast_nonneg hkb
  calc
    _ ≤ k * ((N * ka : ℝ) / (e a : ℕ) + 2 * (D : ℝ)) +
        k * ((N * kb : ℝ) / (e b : ℕ) + 2 * (D : ℝ)) :=
      add_le_add (mul_le_mul_of_nonneg_right ha (by positivity))
        (mul_le_mul_of_nonneg_right hb (by positivity))
    _ = ((N * ka : ℝ) / (e a : ℕ) + (N * kb : ℝ) / (e b : ℕ) + 4 * (D : ℝ)) * k := by
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (add_le_add hshifts le_rfl) hk

/-- Pure time transports contribute at most one plus twice the Taylor order per step at
scale `k`. All other coordinates have pole allowance zero. See trchoice 78–85 and
Addendum Proposition 44. -/
theorem timeCost_pit_le {p : Nat.Primes} {σ : K →+* completedAt (some p)}
    {t : L} {D : ℕ} {n C k : ℝ} {w : GrowthBudget K e}
    (h : TimeCost σ t D n C w) (S : L → ℝ) (hS : S t ≤ k) (hk : 0 ≤ k) :
    w.pit S ≤ (n * (1 + 2 * (D : ℝ))) * k := by
  classical
  have hm : w.m = Pi.single t (w.m t) := by
    funext l
    by_cases hl : l = t
    · subst l
      simp
    · simp [Pi.single_eq_of_ne hl, h.regular l hl]
  rw [GrowthBudget.pit, hm, depth_single_coord]
  have he : ((e t : ℕ) : ℝ) ≠ 0 := by positivity
  have hp : (0 : ℝ) ≤ w.m t := Int.cast_nonneg (w.m_nonneg t)
  calc
    _ ≤ (k / (e t : ℕ)) * (w.m t : ℝ) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hS (by positivity)) hp
    _ ≤ (k / (e t : ℕ)) * ((e t : ℕ) * (n * (1 + 2 * (D : ℝ)))) :=
      mul_le_mul_of_nonneg_left h.pole (div_nonneg hk (by positivity))
    _ = _ := by
      field_simp [he]

/-- The terminal budget obtained by merging ramp and Taylor costs satisfies the pit bound in
moving-order units. The dyadic level fits `k`, so the Taylor order is bounded by the moving
order. See trchoice 65–85 and Addendum Proposition 44. -/
theorem terminal_pit_le_of_timeCost {k M n C : ℝ} {m b j : ℕ}
    (hk : 2 ≤ k) (hm : (2 : ℝ) ^ m ≤ k) (c : Cutoffs k (Flags.Amplitude.dyadic m) b j)
    {p : Nat.Primes} {σ : K →+* completedAt (some p)} {t : L}
    {ramp taylor : GrowthBudget K e} (S : L → ℝ) (hS : S t ≤ k)
    (hn : 0 ≤ n) (ht : TimeCost σ t (2 ^ c.taylor) n C taylor)
    (hr : ramp.pit S ≤ (M + 4 * (2 : ℝ) ^ c.moving) * k) :
    (ramp.merge taylor).pit S ≤ (M + n + (4 + 2 * n) * (2 : ℝ) ^ c.moving) * k := by
  have hk₀ : 0 ≤ k := by linarith only [hk]
  have horder : (2 : ℝ) ^ c.taylor ≤ 2 ^ c.moving :=
    (le_add_of_nonneg_left (zero_le_one : (0 : ℝ) ≤ 1)).trans
      ((le_mul_of_one_le_right (by positivity) (by linarith only [hk])).trans
        (c.taylor_le_moving hk hm))
  have htime := timeCost_pit_le ht S hS hk₀
  push_cast at htime
  have htime' : taylor.pit S ≤ (n * (1 + 2 * (2 : ℝ) ^ c.moving)) * k :=
    htime.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left horder zero_le_two)) hn) hk₀)
  rw [MergedBudgets.pit_merge]
  exact (add_le_add hr htime').trans_eq (by ring)

end SectionConjecture.LogBound.OperandCosts
