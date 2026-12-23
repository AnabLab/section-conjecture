import SectionConjecture.LogBound.FlagMetric.Scale

/-!
# Both bounds for the whole flag at finite time

Lemma 15.2 (`lem:source`). The entropy inequality for a shifted
product can be applied successively to obtain one side directly.
The other side uses grading. Both bounds involve the actual sum
of restriction sizes in the paired register.
-/

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.Circuit
open Nonstandard Grid Wire Wire.Register
open scoped Alphabet

namespace SectionConjecture.LogBound.FlagMetric

noncomputable section

open ValuedLattice

namespace Chain

variable [M : World] [Arith M] [Rules M] [DistanceKit M]
  {a : ★ Arena} {A B C : Wire} {ρ : ★ ℝ} {t : Temp} {b : RegisterModel ρ a t}
  {x : B.Register a} {X : b.Obj B} {s : ℝ}

/-- Lemma 15.2. Apply the incremental reading inequality at every
cut, working out from the finest restriction. The chart on the
colder factors need only present the composite projection. -/
theorem increment (f : Chain A) (hx : b.Rep x X) {e : Chart A B C}
    {i : Hom A B} (h : Projects e i) (hi : i.Inj) (hs : 0 ≤ s) :
    value ρ t x (cold a t B) + 2 * realEmbed s * f.total (pull i X) ≤
      value ρ t x (append t e (f.ray a t (tick t s))) := by
  induction f generalizing C with
  | stop => rw [total, mul_zero, add_zero, ray, Rules.append_cold]
  | step j p hj d hd g ih =>
    obtain ⟨w, hw, eq⟩ := ProjectionRules.comp h (ProjectionRules.proj hd)
    have a₁ := ih hw (hi.comp hj.inj)
    rw [total, ← pull_comp, mul_add, ← add_assoc, ray, eq]
    exact (add_le_add a₁ le_rfl).trans
      (value_raise hx hw (hi.comp hj.inj) (g.ray a t (tick t s)) hs)

/-- Lower bound for the whole reading, with the loss of just one
cold squared distance. -/
theorem from_cold (f : Chain B) (hx : b.Rep x X) (hs : 0 ≤ s) :
    value ρ t x (cold a t B) + 2 * realEmbed s * f.total X ≤
      value ρ t x (f.ray a t (tick t s)) := by
  cases f with
  | stop => rw [total, mul_zero, add_zero, ray]
  | step i p hi e he g =>
    have h := ProjectionRules.proj he
    have a₁ := g.increment hx h hi.inj hs
    rw [total, mul_add, ← add_assoc, ray]
    exact (add_le_add a₁ le_rfl).trans (value_raise hx h hi.inj (g.ray a t (tick t s)) hs)

/-- Upper bound for the same reading. Grade at each cut and count
the full shift on the surviving factor by its restriction length. -/
theorem by_grading (f : Chain B) (hx : b.Rep x X) (s : ℝ) :
    value ρ t x (f.ray a t (tick t s)) ≤ 2 * realEmbed s * f.total X := by
  induction f with
  | stop =>
    rw [ray, total, mul_zero, value, score, DistanceKit.rd_self, zero_pow (by decide : 2 ≠ 0)]
    have h : 0 ≤ area t ρ := mul_nonneg b.good.width_pos.le (b.good.huge b.huge).nonneg
    exact (zoom_mono h (sub_le_self _ (sq_nonneg _))).trans_eq (map_zero _)
  | step i p hi e he g ih =>
    have h := hx.left he
    rw [ray, total, mul_add]
    refine (value_grade hx e ((g.ray a t (tick t s)).shift (tick t s))).trans ?_
    rw [value_full h]
    exact add_le_add (ih h) le_rfl

end Chain

end
end SectionConjecture.LogBound.FlagMetric
