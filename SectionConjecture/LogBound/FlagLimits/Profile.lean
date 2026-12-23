import SectionConjecture.LogBound.Flags.Size

/-!
# Measurements before taking the common mean

Lemma 15.2 (`lem:source`) and Theorem 17.4 (`thm:short`). Every
coordinate is taken before the limit in the reading time.
-/

open Filter Topology

namespace SectionConjecture.LogBound.FlagLimits

noncomputable section

open Flags

/-- Coordinates for an entire flag. The layer at index zero is kept
in both the squared speed and the graded residual. -/
inductive Axis
  | len (j : ℕ)
  | layer (j : ℕ)
  | loss (j : ℕ)
  | signal (t : ℕ)
  | probe (j t : ℕ)

open Axis

/-- A list of measurements before taking square roots or dividing
by the reading time. -/
abbrev Profile := Axis → ℝ

/-- Coordinate bounds. Intervals may grow with the requested time. -/
def box (C : ℝ) : Axis → Set ℝ
  | .signal t => Set.Icc (-C) ((t : ℝ) ^ 2 * C)
  | .probe _ t => Set.Icc (-C) (2 * t * C)
  | _ => Set.Icc 0 C

/-- Sum of the squared speeds of all pieces. -/
def speed (b : ℕ) (z : Profile) : ℝ := ∑ j ∈ Finset.range (b+1), z (layer j)

/-- Total length in the whole-flag reading. -/
def amount (b : ℕ) (z : Profile) : ℝ := ∑ j ∈ Finset.range b, z (len (j+1))

/-- All distances are squared. Each condition survives a common
mean and a pointwise limit. The gain at time zero is minus the
squared distance to cold. -/
structure Valid (b : ℕ) (C : ℝ) (z : Profile) : Prop where
  bounded : ∀ i, z i ∈ box C i
  stop : z (len (b+1)) = 0
  cap : speed b z ≤ C
  positive : ∀ t : ℕ, z (signal t) ≤ (t : ℝ) ^ 2 * speed b z
  along : ∀ t T : ℕ, t < T →
    (1 - (t : ℝ) / T) * z (signal 0) + ((t : ℝ) / T) * z (signal T) ≤ z (signal t)
  near : ∀ j < b, ∀ t : ℕ,
    z (signal 0) + 2 * t * z (len (j+1)) ≤ z (probe (j+1) t)
  far : ∀ j < b, ∀ t : ℕ, z (probe (j+1) t) ≤ 2 * t * z (len (j+1))
  nested : ∀ t : ℕ, (∑ j ∈ Finset.range b, z (probe (j+1) t)) ≤ z (signal t)
  grade : ∀ t : ℕ, z (signal t) + (∑ j ∈ Finset.range (b+1), z (loss j)) ≤
    2 * t * amount b z

/-- Recover the two squared distances at an ordinary time. -/
def reading (b : ℕ) (z : Profile) (t : ℕ) : Reading where
  anchorSq := (t : ℝ) ^ 2 * speed b z
  rms := Real.sqrt ((t : ℝ) ^ 2 * speed b z - z (signal t))
  nonneg := Real.sqrt_nonneg _

namespace Valid

variable {b : ℕ} {C : ℝ} {z : Profile} (h : Valid b C z)

include h

/-- The squared RMS recovers the averaged squared distance. -/
theorem square (t : ℕ) :
    (reading b z t).rms ^ 2 = (t : ℝ) ^ 2 * speed b z - z (signal t) :=
  Real.sq_sqrt (sub_nonneg.mpr (h.positive t))

/-- The original gain is unchanged by passage through the reading. -/
theorem value (t : ℕ) : (reading b z t).value = z (signal t) := by
  rw [Reading.value, h.square]
  exact sub_sub_cancel _ _

/-- Total measured length is nonnegative. -/
theorem nonneg : 0 ≤ amount b z :=
  Finset.sum_nonneg fun j _ => (show z (len (j+1)) ∈ Set.Icc 0 C from h.bounded (len (j+1))).1

/-- Uniform squared speed bound. -/
theorem anchor_bound (t : ℕ) : (reading b z t).anchorSq ≤ (t : ℝ) ^ 2 * C :=
  mul_le_mul_of_nonneg_left h.cap (sq_nonneg _)

end Valid

end
end SectionConjecture.LogBound.FlagLimits
