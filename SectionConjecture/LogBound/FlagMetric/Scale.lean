import SectionConjecture.LogBound.FlagMetric.Chain

/-!
# Metric units for paired registers

Sections 15 and 20. Use the original cap width once in lengths
and twice in squared distances. This identifies the coefficient
in the incremental estimates with the valued-lattice size.
-/

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.Circuit
open Nonstandard Grid Wire Wire.Register
open scoped Alphabet

namespace SectionConjecture.LogBound.FlagMetric

noncomputable section

open ValuedLattice

variable [M : World] [Arith M] {a : ★ Arena} {A B C : Wire}
  {t : Temp} {ρ : ★ ℝ}

/-- Time in the original units of the arena (§20). -/
def tick (t : Temp) (s : ℝ) : ★ ℝ := realEmbed s * t.width

/-- The squared metric uses the square of the width, and the
logarithmic scale once. -/
def area (t : Temp) (ρ : ★ ℝ) : ★ ℝ := t.width * t.unit ρ

/-- Normalized reading in the arena. -/
def value (ρ : ★ ℝ) (t : Temp) (x y : B.Register a) : ★ ℝ :=
  zoom (area t ρ) (score t x y)

/-- Scale conversion for the length term in a reading. -/
theorem scale (ht : t.Good) (ρ : ★ ℝ) (s : ℝ) (m : ★ ℝ) :
    zoom (area t ρ) (2 * tick t s * m) =
      2 * realEmbed s * zoom (t.unit ρ) m := by
  have e : 2 * tick t s * m / area t ρ = realEmbed (2 * s) * (m / t.unit ρ) := by
    rw [area, tick, map_mul, map_ofNat, ← mul_div_assoc]
    rw [show 2 * (realEmbed s * t.width) * m = t.width * (2 * realEmbed s * m) by ring,
      mul_div_mul_left _ _ ht.width_pos.ne']
  rw [zoom_apply, e, trim_real_mul, map_mul, map_ofNat, zoom_apply]

variable [Rules M] [ChartKit M] {b : RegisterModel ρ a t} {x : B.Register a}
    {X : b.Obj B}

/-- The full hot shift counts the length of the represented point. -/
theorem value_full (hx : b.Rep x X) (q : B.Register a) (s : ℝ) :
    value ρ t x (q.shift (tick t s)) =
      value ρ t x q + 2 * realEmbed s * size X := by
  rw [value, Rules.full, map_add, scale b.good, hx.size, value]

/-- Each shift of the chosen factor reads its pullback, including
when the cut has been composed with earlier cuts. -/
theorem value_raise (hx : b.Rep x X) {e : Chart A B C} {i : Hom A B}
    (h : Projects e i) (hi : i.Inj) (q : A.Register a) {s : ℝ} (hs : 0 ≤ s) :
    value ρ t x (append t e q) + 2 * realEmbed s * size (pull i X) ≤
      value ρ t x (append t e (q.shift (tick t s))) := by
  have hk : 0 ≤ tick t s := mul_nonneg (map_nonneg realEmbed hs) b.good.width_pos.le
  have hw : 0 ≤ area t ρ :=
    mul_nonneg b.good.width_pos.le (b.good.huge b.huge).nonneg
  have h₁ := zoom_mono hw (Rules.raise t e x q hk)
  rw [map_add, scale b.good, ← h.size hi hx] at h₁
  exact h₁

/-- Passing to the graded factor can only increase the reading. -/
theorem value_grade (_hx : b.Rep x X) (e : Chart A B C) (q : A.Register a) :
    value ρ t x (append t e q) ≤ value ρ t (e.left x) q := by
  have hw : 0 ≤ area t ρ :=
    mul_nonneg b.good.width_pos.le (b.good.huge b.huge).nonneg
  exact zoom_mono hw (Rules.grade t e x q)

end
end SectionConjecture.LogBound.FlagMetric
