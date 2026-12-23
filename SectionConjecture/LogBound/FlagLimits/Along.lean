import SectionConjecture.LogBound.FlagMetric.Chord
import SectionConjecture.LogBound.FlagLimits.Zoom

/-!
# Segment estimates before the mean

Lemma 15.2 (`lem:source`). Use the squared-distance inequality
in the original arena and the same units at every time.
-/

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.Circuit
open Nonstandard Grid Wire Wire.Register
open scoped Alphabet

namespace SectionConjecture.LogBound.FlagMetric

noncomputable section

variable [M : World] [Arith M] [Rules M] [DistanceKit M] [Chord M]
  {a : ★ Arena} {A : Wire} {t : Temp} {ρ : ★ ℝ}

/-- Concavity of gain follows from the interpolation estimate
and the exact distances along the flag. -/
theorem Chain.concave (f : Chain A) (t : Temp) (x : A.Register a)
    (u : ★ ℝ) {r : ★ ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    (1 - r) * score t x (cold a t A) + r * score t x (f.ray a t u) ≤
      score t x (f.ray a t (r*u)) := by
  have h := f.convex t x u hr hr'
  have hs : rd (cold a t A) (f.ray a t (r*u)) ^ 2 =
      r ^ 2 * rd (cold a t A) (f.ray a t u) ^ 2 := by
    rw [← f.start a t, f.distance, f.distance]
    ring
  unfold score
  rw [hs, DistanceKit.rd_self, zero_pow (by decide : 2 ≠ 0)]
  linarith only [h]

/-- The segment condition at ordinary integer times. This is linear
in the normalized gains, including the one at zero. -/
theorem Chain.along (f : Chain A) (ht : t.Good) (hρ : 0 ≤ ρ)
    (x : A.Register a) {m n : ℕ} (hmn : m < n) :
    realEmbed (1 - (m : ℝ) / n) * value ρ t x (cold a t A) +
      realEmbed ((m : ℝ) / n) * value ρ t x (f.ray a t (tick t n)) ≤
      value ρ t x (f.ray a t (tick t m)) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le m).trans_lt hmn
  have hl : (m : ℝ) / n ≤ 1 := (div_le_one hn).mpr (by exact_mod_cast hmn.le)
  have hr : 0 ≤ realEmbed ((m : ℝ) / n) := map_nonneg realEmbed (by positivity)
  have hr' : realEmbed ((m : ℝ) / n) ≤ 1 := by simpa using realEmbed.monotone' hl
  have h := zoom_mono (area_nonneg ht hρ) (f.concave t x (tick t n) hr hr')
  have hs : realEmbed ((m : ℝ) / n) * tick t n = tick t m := by
    rw [tick, ← mul_assoc, ← map_mul, div_mul_cancel₀ _ hn.ne', tick]
  rw [hs, map_add, show 1 - realEmbed ((m : ℝ)/n) = realEmbed (1 - (m : ℝ)/n)
    by rw [map_sub, map_one], zoom_real, zoom_real] at h
  exact h

end
end SectionConjecture.LogBound.FlagMetric
