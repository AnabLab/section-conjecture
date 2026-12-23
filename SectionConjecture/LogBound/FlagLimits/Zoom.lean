import SectionConjecture.LogBound.FlagMetric.Scale

/-!
# Squared distances in the working units

Sections 15 and 20. Both factors of cap width cancel in the
squared anchor distance. The cold distance has a mass bound.
-/

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.Circuit
open Nonstandard Grid Wire Wire.Register
open scoped Alphabet

namespace SectionConjecture.LogBound.FlagMetric

noncomputable section

variable [M : World] [Arith M]

/-- The normalization keeps multiplication by ordinary scalars. -/
theorem zoom_real (ρ : ★ ℝ) (r : ℝ) (x : ★ ℝ) :
    zoom ρ (realEmbed r * x) = realEmbed r * zoom ρ x := by
  rw [zoom_apply, mul_div_assoc, trim_real_mul, zoom_apply]

/-- Both time factors cancel the cap width in a squared distance. -/
theorem zoom_sq {t : Temp} (ht : t.Good) (ρ : ★ ℝ) (s : ℝ) (k : ★ ℝ) :
    zoom (area t ρ) (tick t s ^ 2 * k) = realEmbed s ^ 2 * zoom ρ k := by
  have eq : tick t s ^ 2 * k = realEmbed (s ^ 2) * (t.width * (t.width * k)) := by
    rw [tick, map_pow]
    ring
  rw [eq, zoom_real, map_pow, area]
  change _ * zoom (t.unit (t.unit ρ)) _ = _
  rw [ht.zoom_width_mul, ht.zoom_width_mul]

variable {a : ★ Arena} {A : Wire} {t : Temp} {ρ : ★ ℝ}

/-- The squared-distance normalization has a positive denominator. -/
theorem area_nonneg (ht : t.Good) (hρ : 0 ≤ ρ) : 0 ≤ area t ρ :=
  mul_nonneg ht.width_pos.le (mul_nonneg ht.width_pos.le hρ)

/-- The gain at cold is minus the normalized squared distance. -/
theorem cold_value [DistanceKit M] (x : A.Register a) (t : Temp) (ρ : ★ ℝ) :
    value ρ t x (cold a t A) = -zoom (area t ρ) (rd x (cold a t A) ^ 2) := by
  rw [value, score, DistanceKit.rd_self, zero_pow (by decide : 2 ≠ 0), zero_sub, map_neg]

namespace Chain

variable [Rules M] [DistanceKit M] {b : RegisterModel ρ a t}
  {x : A.Register a} {X : b.Obj A}

/-- Gain as the difference of the two squared distances at ordinary time s. -/
theorem signal_eq (f : Chain A) (ht : t.Good) (ρ : ★ ℝ) (x : A.Register a) (s : ℝ) :
    value ρ t x (f.ray a t (tick t s)) = realEmbed s ^ 2 * zoom ρ f.speed -
      zoom (area t ρ) (rd x (f.ray a t (tick t s)) ^ 2) := by
  rw [value, score, map_sub, ← f.start a t, f.distance, zero_sub, neg_sq, zoom_sq ht]

/-- The gain is bounded by the squared anchor distance. -/
theorem signal_le (f : Chain A) (ht : t.Good) (hρ : 0 ≤ ρ) (x : A.Register a) (s : ℝ) :
    value ρ t x (f.ray a t (tick t s)) ≤ realEmbed s ^ 2 * zoom ρ f.speed := by
  rw [f.signal_eq ht]
  exact sub_le_self _ (zoom_nonneg (area_nonneg ht hρ) (sq_nonneg _))

omit [Rules M] in
/-- Cold is within the mass bound for a represented point. -/
theorem cold_le (hx : b.Rep x X) :
    -ValuedLattice.size X ≤ value ρ t x (cold a t A) := by
  rw [cold_value, neg_le_neg_iff, zoom_apply, area, Temp.unit, ← mul_assoc,
    ← pow_two, ← div_div, ← div_pow]
  exact hx.cold_le

end Chain

end
end SectionConjecture.LogBound.FlagMetric
