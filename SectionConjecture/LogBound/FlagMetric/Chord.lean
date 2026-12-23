import SectionConjecture.LogBound.FlagMetric.Chain

/-!
# Interpolation along a whole flag

Lemma 15.2 (`lem:source`). The interpolation point is specified
by the exact speed computation, before taking any averages.
-/

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.Circuit
open Nonstandard Grid Wire Wire.Register
open scoped Alphabet

namespace SectionConjecture.LogBound.FlagMetric

noncomputable section

open OAI.NumberTheory.Transcendence.Schanuel.CAT

/-- Squared distances alone suffice for the segment condition of
Lemma 15.2. In particular a zero-speed ray is allowed. -/
theorem squared_chord {Y : Type*} [MetricSpace Y] [Space Y] {r : ℝ} (hr : 0 ≤ r)
    (hr' : r ≤ 1) (c y z x : Y)
    (hf : dist y c ^ 2 = r ^ 2 * dist c z ^ 2)
    (hg : dist y z ^ 2 = (1 - r) ^ 2 * dist c z ^ 2) :
    dist x y ^ 2 ≤ (1 - r) * dist x c ^ 2 + r * dist x z ^ 2 -
      r * (1 - r) * dist c z ^ 2 := by
  let p : unitInterval := ⟨r, hr, hr'⟩
  have hy : y = chord c z p := by
    apply eq_chord
    · exact le_of_sq_le_sq (by rw [mul_pow]; exact hf.le) (mul_nonneg hr dist_nonneg)
    · exact le_of_sq_le_sq (by rw [mul_pow]; exact hg.le)
        (mul_nonneg (sub_nonneg.mpr hr') dist_nonneg)
  rw [hy, mul_comm r (1 - r)]
  exact cn c z p x

/-- CAT(0) condition imposed on the same worlds as the reading estimates. -/
class Chord (M : World) [Arith M] : Prop where
  sq {a : ★ Arena} {A : Wire} {r : ★ ℝ} (hr : 0 ≤ r)
    (hr' : r ≤ 1) (c y z x : A.Register a)
    (hf : rd y c ^ 2 = r ^ 2 * rd c z ^ 2)
    (hg : rd y z ^ 2 = (1 - r) ^ 2 * rd c z ^ 2) :
    rd x y ^ 2 ≤ (1 - r) * rd x c ^ 2 + r * rd x z ^ 2 -
      r * (1 - r) * rd c z ^ 2

/-- All four points are in the original arena. -/
theorem Chord.event : ∀ᵂ M, Chord M := by
  eventually M =>
  refine ⟨?_⟩
  transfer
  intro a A r hr hr' c y z x
  exact squared_chord hr hr' c y z x

variable [M : World] [Arith M] [Rules M] [DistanceKit M]
  {a : ★ Arena} {A : Wire}

/-- Interpolation along the whole flag ray. -/
theorem Chain.convex [Chord M] (f : Chain A) (t : Temp) (x : A.Register a) (u : ★ ℝ)
    {r : ★ ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    rd x (f.ray a t (r*u)) ^ 2 ≤
      (1 - r) * rd x (cold a t A) ^ 2 + r * rd x (f.ray a t u) ^ 2 -
        r * (1 - r) * rd (cold a t A) (f.ray a t u) ^ 2 := by
  apply Chord.sq hr hr'
  · rw [← f.start a t, distance, distance]
    ring
  · rw [← f.start a t, distance, distance]
    ring

end
end SectionConjecture.LogBound.FlagMetric
