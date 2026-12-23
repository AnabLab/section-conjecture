import SectionConjecture.LogBound.FlagLimits.Along
import SectionConjecture.LogBound.FlagLimits.Vector

/-!
# Measured profiles for all the prescribed times

Lemma 15.2 (`lem:source`). The real numbers at a fixed stage are
standard parts of the actual coordinates, including all the
pullbacks, the full grading and single-subgroup readings.
-/

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.Circuit
open Nonstandard Grid Wire Wire.Register
open scoped Alphabet

namespace SectionConjecture.LogBound.FlagMetric

noncomputable section

open ValuedLattice FlagLimits

namespace Chain

variable [M : World] [Arith M] [DistanceKit M]
  {a : ★ Arena} {B : Wire} {ρ : ★ ℝ} {t : Temp} {b : RegisterModel ρ a t}
  {x : B.Register a} {X : b.Obj B} {s : ℝ}

variable {C : ℝ} {f : Chain B}

/-- The extra entry after the final positive level is zero. -/
theorem term_end (f : Chain B) (X : b.Obj B) : f.term X f.count = 0 := by
  induction f with
  | stop => rfl
  | step i p hi e he g ih => exact ih (pull i X)

variable [Rules M] [Discard M]

/-- Exact total measured by the original valuation. -/
theorem Cap.amount (h : f.Cap ρ C) (hx : b.Rep x X) :
    realEmbed (FlagLimits.amount f.count (f.profile X x)) = f.total X := by
  rw [FlagLimits.amount, map_sum, ← f.sum_term]
  exact Finset.sum_congr rfl fun j _ => (h.coordinates hx (.len (j+1))).1

/-- The graded anchor coordinates recover the actual squared speed. -/
theorem Cap.slope (h : f.Cap ρ C) (hx : b.Rep x X) :
    realEmbed (FlagLimits.speed f.count (f.profile X x)) = zoom ρ f.speed := by
  rw [FlagLimits.speed, map_sum, ← f.components]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [(h.coordinates hx _).1, vector, ite_eq_left (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]

/-- Zero time is the cold anchor of the whole group. -/
theorem Cap.zero (h : f.Cap ρ C) (hx : b.Rep x X) :
    realEmbed (f.profile X x (.signal 0)) = value ρ t x (cold a t B) := by
  rw [(h.coordinates hx _).1, vector, Nat.cast_zero, tick, map_zero, zero_mul, f.start]

/-- All residuals refer to the same successive grading. -/
theorem Cap.residual (h : f.Cap ρ C) (hx : b.Rep x X) :
    realEmbed (∑ j ∈ Finset.range (f.count+1), f.profile X x (.loss j)) =
      ∑ j ∈ Finset.range (f.count+1), f.lost t ρ x j := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [(h.coordinates hx _).1, vector, ite_eq_left (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]

/-- All individual gains at the same time in the coordinates of
the nested reading. -/
theorem Cap.individual (h : f.Cap ρ C) (hx : b.Rep x X) (n : ℕ) :
    realEmbed (∑ j ∈ Finset.range f.count, f.profile X x (.probe (j+1) n)) =
      ∑ j ∈ Finset.range f.count, value ρ t x (f.one a t (tick t n) j) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [(h.coordinates hx _).1, vector, ite_eq_left (Finset.mem_range.mp hj)]

/-- Lemma 15.2 in the original geometric space, with all the data
for the subsequent weighted average. The same profile realizes
every time and includes the individual restrictions. -/
theorem Cap.valid [Chord M] (h : f.Cap ρ C) (hf : 0 < f.count) (hx : b.Rep x X) :
    Valid f.count C (f.profile X x) := by
  have e := fun k => (h.coordinates hx k).1
  constructor
  · intro k
    exact (h.coordinates hx k).2
  · change st (f.term X f.count) = 0
    rw [f.term_end, st_zero]
  · apply reflect (M := M)
    rw [h.slope hx]
    exact h.speed
  · intro n
    apply reflect (M := M)
    rw [e, vector, map_mul, map_pow, h.slope hx]
    exact f.signal_le b.good b.huge.nonneg _ _
  · intro m n hmn
    apply reflect (M := M)
    rw [map_add, map_mul, map_mul _ ((m : ℝ) / n), h.zero hx, e, e, vector, vector]
    exact f.along b.good b.huge.nonneg x hmn
  · intro j hj n
    apply reflect (M := M)
    rw [map_add, map_mul, map_mul, map_ofNat, h.zero hx, e, e, vector, vector, ite_eq_left hj]
    exact (f.individual hx (Nat.cast_nonneg (α := ℝ) n) j hj).1
  · intro j hj n
    apply reflect (M := M)
    rw [map_mul, map_mul, map_ofNat, e, e, vector, vector, ite_eq_left hj]
    exact (f.individual hx (Nat.cast_nonneg (α := ℝ) n) j hj).2
  · intro n
    apply reflect (M := M)
    rw [h.individual hx n, e, vector]
    exact f.nested hf hx (Nat.cast_nonneg n)
  · intro n
    apply reflect (M := M)
    rw [map_add, map_mul, map_mul, map_ofNat, h.amount hx, h.residual hx, e, vector]
    exact f.with_loss hx n

end Chain

end
end SectionConjecture.LogBound.FlagMetric
