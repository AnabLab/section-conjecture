import SectionConjecture.LogBound.FlagMetric.Scale

/-!
# Actual single-subgroup readings

Lemma 15.2 (`lem:source`). Record the reading of each single
restriction separately in the coordinates of the entire flag.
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

/-- One restriction at the first cut. The chart may carry extra
cold factors inherited from other cuts. -/
theorem single_cut (hx : b.Rep x X) {e : Chart A B C} {i : Hom A B}
    (h : Projects e i) (hi : i.Inj) (hs : 0 ≤ s) :
    let r := append t e ((cold a t A).shift (tick t s))
    value ρ t x (cold a t B) + 2 * realEmbed s * size (pull i X) ≤ value ρ t x r ∧
    value ρ t x r ≤ 2 * realEmbed s * size (pull i X) := by
  constructor
  · simpa only [Rules.append_cold] using value_raise hx h hi (cold a t A) hs
  · refine (value_grade hx e ((cold a t A).shift (tick t s))).trans ?_
    rw [value, Rules.full, map_add, scale b.good, h.size hi hx]
    refine add_le_of_nonpos_left ?_
    have hw : 0 ≤ area t ρ := mul_nonneg b.good.width_pos.le (b.good.huge b.huge).nonneg
    rw [score, DistanceKit.rd_self, zero_pow (by decide : 2 ≠ 0)]
    exact (zoom_mono hw (sub_le_self _ (sq_nonneg _))).trans_eq (map_zero _)

/-- The individual reference for positive level j+1. -/
def one (a : ★ Arena) (t : Temp) (u : ★ ℝ) : {B : Wire} → Chain B → ℕ → B.Register a
  | _, .stop B, _ => cold a t B
  | _, .step (A := A) _ _ _ e _ _, 0 => append t e ((cold a t A).shift u)
  | _, .step _ _ _ e _ g, j+1 => append t e (g.one a t u j)

/-- The pullback length at positive level j+1. -/
def term : {B : Wire} → Chain B → b.Obj B → ℕ → ★ ℝ
  | _, .stop _, _, _ => 0
  | _, .step i _ _ _ _ _, X, 0 => size (pull i X)
  | _, .step i _ _ _ _ g, X, j+1 => g.term (pull i X) j

omit [Rules M] in
/-- The list of measured lengths sums to the total used in the
finite-time bounds. -/
theorem sum_term (f : Chain B) (X : b.Obj B) :
    (∑ j ∈ Finset.range f.count, f.term X j) = f.total X := by
  induction f with
  | stop => simp [count, total]
  | step i p h e he g ih =>
    rw [count, Finset.sum_range_succ', total]
    simp only [term, ih]

/-- Each actual individual reading has the same cold allowance,
even in the extended coordinate systems. -/
theorem one_ext (f : Chain A) (hx : b.Rep x X) {e : Chart A B C}
    {i : Hom A B} (h : Projects e i) (hi : i.Inj) (hs : 0 ≤ s) (j : ℕ) (hj : j < f.count) :
    let z := value ρ t x (append t e (f.one a t (tick t s) j))
    let m := 2 * realEmbed s * f.term (pull i X) j
    value ρ t x (cold a t B) + m ≤ z ∧ z ≤ m := by
  induction f generalizing C j with
  | stop => simp [count] at hj
  | step k p hk d hd g ih =>
    obtain ⟨w, hw, eq⟩ := ProjectionRules.comp h (ProjectionRules.proj hd)
    cases j with
    | zero =>
      simp only [one, term, eq, ← pull_comp]
      exact single_cut hx hw (hi.comp hk.inj) hs
    | succ j =>
      simp only [one, term, eq, ← pull_comp]
      exact ih hw (hi.comp hk.inj) j (Nat.lt_of_succ_lt_succ hj)

/-- The one-subgroup inequalities of Lemma 15.2 in the same arena
as the entire flag. -/
theorem individual (f : Chain B) (hx : b.Rep x X) (hs : 0 ≤ s)
    (j : ℕ) (hj : j < f.count) :
    let z := value ρ t x (f.one a t (tick t s) j)
    let m := 2 * realEmbed s * f.term X j
    value ρ t x (cold a t B) + m ≤ z ∧ z ≤ m := by
  cases f with
  | stop => simp [count] at hj
  | step i p hi e he g =>
    cases j with
    | zero => exact single_cut hx (ProjectionRules.proj he) hi.inj hs
    | succ j =>
      exact g.one_ext hx (ProjectionRules.proj he) hi.inj hs j (Nat.lt_of_succ_lt_succ hj)

end Chain

end
end SectionConjecture.LogBound.FlagMetric
