import SectionConjecture.LogBound.FlagLimits.CoordinateBounds
import SectionConjecture.LogBound.FlagLimits.Profile

/-!
# Returning to real measurements

Section 15 (`sec:metric`). Normalize by the common scale and
take standard parts of the full, graded and individual readings.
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

/-- The internal values of all coordinates from one represented
object. Only the supported pieces enter the flag calculation. -/
def vector (f : Chain B) (X : b.Obj B) (x : B.Register a) : Axis → ★ ℝ
  | .len 0 => size X
  | .len (j+1) => f.term X j
  | .layer j => if j ≤ f.count then f.component ρ j else 0
  | .loss j => if j ≤ f.count then f.lost t ρ x j else 0
  | .signal n => value ρ t x (f.ray a t (tick t n))
  | .probe 0 _ => 0
  | .probe (j+1) n => if j < f.count then value ρ t x (f.one a t (tick t n) j) else 0

/-- All real coordinates use the same representative and
standard part. -/
def profile (f : Chain B) (X : b.Obj B) (x : B.Register a) : Profile :=
  fun k => st (f.vector X x k)

omit [DistanceKit M] in
private theorem decode0 {z : ★ ℝ} (tr : trim z = z) (hl : 0 ≤ z) (hu : z ≤ realEmbed C) :
    realEmbed (st z) = z ∧ st z ∈ Set.Icc 0 C :=
  decode tr (by rwa [map_zero]) hu

omit [DistanceKit M] in
private theorem decode_probe0 (hC : 0 ≤ (realEmbed C : ★ ℝ)) (n : ℕ) :
    realEmbed (st (0 : ★ ℝ)) = (0 : ★ ℝ) ∧ st (0 : ★ ℝ) ∈ Set.Icc (-C) (2 * n * C) := by
  have hc : 0 ≤ C := reflect ((map_zero realEmbed).le.trans hC)
  simp only [st_zero, map_zero, Set.mem_Icc]
  exact ⟨trivial, neg_nonpos.mpr hc, by positivity⟩

omit [DistanceKit M] in
private theorem decoded_lost (f : Chain B) (x : B.Register a) (j : ℕ) :
    trim (f.lost t ρ x j) = f.lost t ρ x j := by
  induction f generalizing j with
  | stop => cases j <;> simp [lost]
  | step i p hi e he g ih => cases j <;> simp [lost, ih]

variable [Rules M] [Discard M]

/-- The exact embedding is important for products by ordinary
real constants, including the interpolation fractions. -/
theorem Cap.coordinates (h : f.Cap ρ C) (hx : b.Rep x X) (k : Axis) :
    realEmbed (f.profile X x k) = f.vector X x k ∧ f.profile X x k ∈ box C k := by
  have hc := h.nonneg b.huge.nonneg
  unfold profile
  cases k with
  | len j =>
    cases j with
    | zero => exact decode0 (size_trim X) (size_nonneg X) (h.size X)
    | succ j =>
      obtain ⟨tr, l, u⟩ := f.term_bound X j
      exact decode0 tr l (u.trans h.mass)
  | layer j =>
    rw [vector]
    split_ifs with hj
    · have g := h.layer b.huge.nonneg j hj
      exact decode0 (trim_zoom ..) g.1 g.2
    · exact decode0 (map_zero _) le_rfl hc
  | loss j =>
    rw [vector]
    split_ifs with hj
    · have g := h.loss hx j hj
      exact decode0 (decoded_lost f x j) g.1 g.2
    · exact decode0 (map_zero _) le_rfl hc
  | signal n =>
    rw [vector]
    have g := h.signal hx (Nat.cast_nonneg (α := ℝ) n)
    exact decode (r := -C) (s := (n : ℝ) ^ 2 * C) (trim_zoom ..)
      (by rw [map_neg]; exact g.1) (by rw [map_mul, map_pow]; exact g.2)
  | probe j n =>
    cases j with
    | zero => exact decode_probe0 hc n
    | succ j =>
      rw [vector]
      split_ifs with hj
      · have g := h.probe hx (Nat.cast_nonneg (α := ℝ) n) j hj
        exact decode (r := -C) (s := 2 * (n : ℝ) * C) (trim_zoom ..)
          (by rw [map_neg]; exact g.1) (by rw [map_mul, map_mul, map_ofNat]; exact g.2)
      · exact decode_probe0 hc n

end Chain

end
end SectionConjecture.LogBound.FlagMetric
