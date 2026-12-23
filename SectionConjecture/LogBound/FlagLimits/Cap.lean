import SectionConjecture.LogBound.FlagMetric.Nested
import SectionConjecture.LogBound.FlagLimits.Layers
import SectionConjecture.LogBound.FlagLimits.Zoom

/-!
# Uniform caps on the paired registers

Lemma 15.2 (`lem:source`) and Theorem 17.4 (`thm:short`). Bound the
coordinates on every member of a family by the same constants.
-/

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.Circuit
open Nonstandard Grid Wire Wire.Register
open scoped Alphabet

namespace SectionConjecture.LogBound.FlagMetric

noncomputable section

open ValuedLattice

variable [M : World] [Arith M] {A B : Wire} {ρ : ★ ℝ}

/-- Reflect an inequality between embedded real coordinates. -/
theorem reflect {r s : ℝ} (h : (realEmbed r : ★ ℝ) ≤ realEmbed s) : r ≤ s := by
  simpa only [st_map_real] using
    (Limited.map_real realEmbed r).st_mono (Limited.map_real realEmbed s) h

/-- A bounded, normalized coordinate is exactly the embedding of
its standard part. The bounds pass to that part. -/
theorem decode {x : ★ ℝ} {r s : ℝ} (tr : trim x = x)
    (lo : realEmbed r ≤ x) (hi : x ≤ realEmbed s) :
    realEmbed (st x) = x ∧ st x ∈ Set.Icc r s := by
  have h := ((Limited.map_real realEmbed s).sub (Limited.map_real realEmbed r)).of_le
    (sub_nonneg.mpr lo) (sub_le_sub hi le_rfl)
  have hx : Limited x := by simpa only [sub_add_cancel] using h.add (Limited.map_real realEmbed r)
  have eq : realEmbed (st x) = x := (trim_of_limited hx).symm.trans tr
  exact ⟨eq, reflect (lo.trans_eq eq.symm), reflect (eq.trans_le hi)⟩

namespace Chain

/-- A common real bound on the mass and speed, fixed before the
choice of time and tolerance. -/
structure Cap (f : Chain B) (ρ : ★ ℝ) (C : ℝ) : Prop where
  mass : B.mass ρ ≤ realEmbed C
  speed : zoom ρ f.speed ≤ realEmbed C

variable [DistanceKit M]

/-- A bound on the group order suffices for all flags of at most
d positive levels. The mass counts both real copies of each label. -/
theorem cap_of_mass (f : Chain B) (hρ : 0 ≤ ρ) (hb : B.Narrow ρ)
    {N : ℝ} (h : st (B.mass ρ) ≤ N) {d : ℕ} (hd : f.count ≤ d) :
    Cap f ρ (((d : ℝ) ^ 2 + 1) * N) := by
  have e : realEmbed (st (B.mass ρ)) = B.mass ρ :=
    (trim_of_limited hb).symm.trans (trim_zoom ..)
  have low := mass_nonneg hρ B
  have high : B.mass ρ ≤ realEmbed N := e.symm.trans_le (realEmbed.monotone' h)
  have hN := low.trans high
  constructor
  · rw [map_mul, map_add, map_pow, map_one]
    exact high.trans (le_mul_of_one_le_left hN (le_add_of_nonneg_left (sq_nonneg _)))
  · apply (zoom_mono hρ f.speed_bound.2).trans
    rw [show (f.count : ★ ℝ) ^ 2 = realEmbed ((f.count : ℝ) ^ 2) by simp, zoom_real]
    rw [map_mul, map_add, map_one]
    exact mul_le_mul ((realEmbed.monotone' (pow_le_pow_left₀ (by positivity)
      (Nat.cast_le.mpr hd) 2)).trans (le_add_of_nonneg_right zero_le_one)) high low
        (add_nonneg (map_nonneg realEmbed (sq_nonneg _)) zero_le_one)

/-- Any measured restriction length lies between zero and the
mass of the ambient register. -/
theorem term_bound {a : ★ Arena} {t : Temp} {b : RegisterModel ρ a t}
    (f : Chain B) (X : b.Obj B) (j : ℕ) :
    trim (f.term X j) = f.term X j ∧ 0 ≤ f.term X j ∧ f.term X j ≤ B.mass ρ := by
  induction f generalizing j with
  | stop => simp [term, mass_nonneg b.huge.nonneg]
  | step i p hi e he g ih =>
    have h := zoom_mono b.huge.nonneg (cut_le hi.inj)
    cases j with
    | zero => exact ⟨size_trim _, size_nonneg _, (size_le _).trans h⟩
    | succ j =>
      obtain ⟨t, l, u⟩ := ih (pull i X) j
      exact ⟨t, l, u.trans h⟩

end Chain

end
end SectionConjecture.LogBound.FlagMetric
