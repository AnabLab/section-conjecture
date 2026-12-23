import SectionConjecture.LogBound.FlagMetric.Single

/-!
# Adding nested readings at the same time

Equation (15.1), Lemma 15.2 (`lem:source`). In the
original arena use the actual reading on the finest subgroup,
then insert each coarser subgroup. The flag must have at least
one positive level since the cold reading can be negative.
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

omit [Arith M] [Rules M] [DistanceKit M] in
/-- A flag with no positive levels is precisely the cold template. -/
theorem no_steps (f : Chain A) (h : f.count = 0) (a : ★ Arena) (t : Temp) (u : ★ ℝ) :
    f.ray a t u = cold a t A := by
  cases f with
  | stop => rfl
  | step => simp [count] at h

/-- The gain of each single cut is no more than the increment in
the gain of any inner reading. -/
theorem insert_le (hx : b.Rep x X) {e : Chart A B C} {i : Hom A B}
    (h : Projects e i) (hi : i.Inj) (hs : 0 ≤ s) (q : A.Register a) :
    value ρ t x (append t e q) +
      value ρ t x (append t e ((cold a t A).shift (tick t s))) ≤
    value ρ t x (append t e (q.shift (tick t s))) :=
  (add_le_add le_rfl (single_cut hx h hi hs).2).trans (value_raise hx h hi q hs)

/-- Nested version of (15.1) under a composite projection. -/
theorem nested_ext (f : Chain A) (hf : 0 < f.count) (hx : b.Rep x X) {e : Chart A B C}
    {i : Hom A B} (h : Projects e i) (hi : i.Inj) (hs : 0 ≤ s) :
    (∑ j ∈ Finset.range f.count, value ρ t x (append t e (f.one a t (tick t s) j))) ≤
      value ρ t x (append t e (f.ray a t (tick t s))) := by
  induction f generalizing C with
  | stop => simp [count] at hf
  | step k p hk d hd g ih =>
    obtain ⟨w, hw, eq⟩ := ProjectionRules.comp h (ProjectionRules.proj hd)
    rw [count, Finset.sum_range_succ']
    simp only [one, ray, eq]
    by_cases hg : g.count = 0
    · simp [hg, g.no_steps hg]
    · exact (add_le_add (ih (Nat.pos_of_ne_zero hg) hw (hi.comp hk.inj)) le_rfl).trans
        (insert_le hx hw (hi.comp hk.inj) hs (g.ray a t (tick t s)))

/-- Lemma 15.2. For the original point, the whole reading dominates
the sum of the actual individual readings at the same time. -/
theorem nested (f : Chain B) (hf : 0 < f.count) (hx : b.Rep x X) (hs : 0 ≤ s) :
    (∑ j ∈ Finset.range f.count, value ρ t x (f.one a t (tick t s) j)) ≤
      value ρ t x (f.ray a t (tick t s)) := by
  cases f with
  | stop => simp [count] at hf
  | step i p hi e he g =>
    rw [count, Finset.sum_range_succ']
    simp only [one, ray]
    by_cases hg : g.count = 0
    · simp [hg, g.no_steps hg]
    · have h := ProjectionRules.proj he
      exact (add_le_add (g.nested_ext (Nat.pos_of_ne_zero hg) hx h hi.inj hs) le_rfl).trans
        (insert_le hx h hi.inj hs (g.ray a t (tick t s)))

end Chain

end
end SectionConjecture.LogBound.FlagMetric
