import SectionConjecture.LogBound.FlagMetric.Rules

/-!
# A flag of subgroups on a paired register

Section 15 (`sec:metric`), with the length and speed measured on
the same sequence of restrictions. All charts may be nonsplit.
-/

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.Circuit
open Nonstandard Grid Wire Wire.Register
open scoped Alphabet

namespace SectionConjecture.LogBound.FlagMetric

noncomputable section

open ValuedLattice

/-- A flag of arbitrary subgroups in §15, read by successive
restrictions. The number of steps is external. The groups may grow. -/
inductive Chain [M : World] : Wire → Type 1
  | stop (A : Wire) : Chain A
  | step {A B C : Wire} (i : Hom A B) (p : Hom B C) (h : i.SES p)
      (e : Chart A B C) (he : e.Honest i p) (f : Chain A) : Chain B

namespace Chain

variable [M : World] {a : ★ Arena} {A B C : Wire}

/-- Number of positive levels, including repetitions. -/
def count : {B : Wire} → Chain B → ℕ
  | _, .stop _ => 0
  | _, .step _ _ _ _ _ f => f.count + 1

/-- Nested template. At each level the remaining active labels
all get another increment, with the complementary factor cold. -/
def ray (a : ★ Arena) (t : Temp) (s : ★ ℝ) : {B : Wire} → Chain B → B.Register a
  | _, .stop B => cold a t B
  | _, .step _ _ _ e _ f => append t e ((f.ray a t s).shift s)

variable [Arith M]

/-- Sum of log orders on the successive restrictions. -/
def weight : {B : Wire} → Chain B → ★ ℝ
  | _, .stop _ => 0
  | _, .step (A := A) _ _ _ _ _ f => f.weight + A.cost

/-- Squared speed in the original units. Raising all remaining
temperatures adds twice their current weighted sum plus their mass. -/
def speed : {B : Wire} → Chain B → ★ ℝ
  | _, .stop _ => 0
  | _, .step (A := A) _ _ _ _ _ f => f.speed + 2 * f.weight + A.cost

/-- Sum of restriction lengths on the measured object. -/
def total [ExactWireKit M] {ρ : ★ ℝ} {b : ValuedLattice ρ} :
    {B : Wire} → Chain B → b.Obj B → ★ ℝ
  | _, .stop _, _ => 0
  | _, .step i _ _ _ _ f, X => f.total (pull i X) + size (pull i X)

variable [Rules M] {t : Temp}

/-- At time zero all levels recombine to the cold anchor. -/
theorem start (f : Chain B) (a : ★ Arena) (t : Temp) : f.ray a t 0 = cold a t B := by
  induction f with
  | stop => rfl
  | step i p h e he f ih => rw [ray, Rules.shift_zero, ih, Rules.append_cold]

/-- Excess length on the reference is linear in the time. -/
theorem temp_ray [FeeKit M] (f : Chain B) (a : ★ Arena) (t : Temp) (s : ★ ℝ) :
    temp t (f.ray a t s) = s * f.weight := by
  induction f with
  | stop => rw [ray, FeeKit.cold_temp, weight, mul_zero]
  | step i p h e he f ih =>
    rw [ray, Rules.append_temp, Rules.shift_temp, ih, weight, mul_add]

/-- Squared displacement between any two times in the same flag. -/
theorem distance [DistanceKit M] (f : Chain B) (a : ★ Arena) (t : Temp) (s u : ★ ℝ) :
    rd (f.ray a t s) (f.ray a t u) ^ 2 = (s - u) ^ 2 * f.speed := by
  induction f with
  | stop => rw [ray, ray, DistanceKit.rd_self, speed, mul_zero, zero_pow (by decide : 2 ≠ 0)]
  | step i p h e he f ih =>
    rw [ray, ray, Rules.append_dist, Rules.shift_sq t, temp_ray, temp_ray, ih, speed]
    ring

end Chain

end
end SectionConjecture.LogBound.FlagMetric
