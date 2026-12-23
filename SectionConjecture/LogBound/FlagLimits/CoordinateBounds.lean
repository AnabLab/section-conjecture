import SectionConjecture.LogBound.FlagLimits.Cap
import SectionConjecture.LogBound.FlagLimits.Discard

/-!
# Pointwise coordinate bounds

Section 15 (`sec:metric`). The same mass and speed bound works for
all the moments needed to form the averaged geometric data.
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

variable [M : World] [Arith M] [DistanceKit M]
  {a : ★ Arena} {B : Wire} {ρ : ★ ℝ} {t : Temp} {b : RegisterModel ρ a t}
  {x : B.Register a} {X : b.Obj B} {s : ℝ}

variable {C : ℝ} {f : Chain B}

/-- The actual length is bounded by the common mass. -/
theorem Cap.size (h : f.Cap ρ C) (X : b.Obj B) : ValuedLattice.size X ≤ realEmbed C :=
  (size_le X).trans h.mass

/-- The carrier may be trivial. -/
theorem Cap.nonneg (h : f.Cap ρ C) (hρ : 0 ≤ ρ) : 0 ≤ realEmbed C :=
  (mass_nonneg hρ B).trans h.mass

/-- The bound for each individual graded speed is independent of
the number and width of the remaining cuts. -/
theorem Cap.layer (h : f.Cap ρ C) (hρ : 0 ≤ ρ) (j : ℕ) (hj : j ≤ f.count) :
    0 ≤ f.component ρ j ∧ f.component ρ j ≤ realEmbed C := by
  have hp (k : ℕ) : 0 ≤ f.component ρ k :=
    zoom_nonneg hρ (mul_nonneg (sq_nonneg _) (f.piece_nonneg k))
  refine ⟨hp j, ?_⟩
  have hs := Finset.single_le_sum (f := f.component ρ) (fun k _ => hp k)
    (Finset.mem_range.mpr (show j < f.count + 1 from Nat.lt_succ_of_le hj))
  rw [f.components] at hs
  exact hs.trans h.speed

variable [Rules M]

/-- The cold reading bounds the sum of all graded residuals. -/
theorem Cap.loss [Discard M] (h : f.Cap ρ C) (hx : b.Rep x X) (j : ℕ)
    (hj : j ≤ f.count) : 0 ≤ f.lost t ρ x j ∧ f.lost t ρ x j ≤ realEmbed C := by
  have hp := f.lost_nonneg b.good b.huge.nonneg x
  have hs := Finset.single_le_sum (f := f.lost t ρ x) (fun k _ => hp k)
    (Finset.mem_range.mpr (show j < f.count + 1 from Nat.lt_succ_of_le hj))
  have hb := f.with_loss hx 0
  rw [tick, map_zero, zero_mul, f.start, mul_zero, zero_mul] at hb
  exact ⟨hp j, hs.trans (by linarith only [hb, cold_le hx, h.size X])⟩

/-- A single cap suffices for the entire reading at every time.
The upper bound includes the square of the time. -/
theorem Cap.signal (h : f.Cap ρ C) (hx : b.Rep x X) {s : ℝ} (hs : 0 ≤ s) :
    -realEmbed C ≤ value ρ t x (f.ray a t (tick t s)) ∧
    value ρ t x (f.ray a t (tick t s)) ≤ realEmbed s ^ 2 * realEmbed C := by
  have hm : 0 ≤ f.total X := by
    rw [← f.sum_term]
    exact Finset.sum_nonneg fun j _ => (f.term_bound X j).2.1
  have ht : 0 ≤ 2 * realEmbed s * f.total X :=
    mul_nonneg (mul_nonneg zero_le_two (map_nonneg realEmbed hs)) hm
  refine ⟨?_, (f.signal_le b.good b.huge.nonneg x s).trans
    (mul_le_mul_of_nonneg_left h.speed (sq_nonneg _))⟩
  exact ((neg_le_neg (h.size X)).trans (cold_le hx)).trans
    ((le_add_of_nonneg_right ht).trans (f.from_cold hx hs))

/-- Each individual probe grows at most linearly with time. -/
theorem Cap.probe (h : f.Cap ρ C) (hx : b.Rep x X) {s : ℝ} (hs : 0 ≤ s)
    (j : ℕ) (hj : j < f.count) :
    -realEmbed C ≤ value ρ t x (f.one a t (tick t s) j) ∧
    value ρ t x (f.one a t (tick t s) j) ≤ 2 * realEmbed s * realEmbed C := by
  have ht := f.individual hx hs j hj
  have hm := (f.term_bound X j).2
  have hn : 0 ≤ 2 * realEmbed s := mul_nonneg zero_le_two (map_nonneg realEmbed hs)
  exact ⟨((neg_le_neg (h.size X)).trans (cold_le hx)).trans
    ((le_add_of_nonneg_right (mul_nonneg hn hm.1)).trans ht.1),
    ht.2.trans (mul_le_mul_of_nonneg_left (hm.2.trans h.mass) hn)⟩

end Chain

end
end SectionConjecture.LogBound.FlagMetric
