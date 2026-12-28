import Mathlib.RingTheory.MvPowerSeries.Derivative
import Mathlib.RingTheory.MvPowerSeries.Trunc
import Mathlib.Algebra.Algebra.Rat
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Cov

/-!
# Derivative words detect the truncated formal series

Each letter adds one to the tested multi-index and introduces a
nonzero integer factor. In characteristic zero every coefficient of
degree below the cutoff can therefore be tested by a word.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PeriodFlags

open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags
open MvPowerSeries

variable {ι L : Type} [Field L] [CharZero L]

/-- Partial derivatives, viewed over the ground field of the connection. -/
def jetPartial (i : ι) : Derivation ℚ (MvPowerSeries ι L) (MvPowerSeries ι L) :=
  (pderiv i).restrictScalars ℚ

private def letters (w : List ι) : ι →₀ ℕ :=
  (w.map fun i => Finsupp.single i 1).sum

private theorem letters_cons (i : ι) (w : List ι) :
    letters (i :: w) = Finsupp.single i 1 + letters w := by
  simp [letters]

private theorem degree_letters (w : List ι) : (letters w).degree = w.length := by
  induction w with
  | nil => simp [letters]
  | cons i w ih => rw [letters_cons, map_add, Finsupp.degree_single, ih, List.length_cons, add_comm]

private theorem letters_surjective (d : ι →₀ ℕ) : ∃ w, letters w = d := by
  induction d using Finsupp.induction₂ with
  | zero => exact ⟨[], rfl⟩
  | add_single i n d _ hn ih =>
    clear hn
    induction n with
    | zero => simpa using ih
    | succ n h =>
      obtain ⟨w, hw⟩ := h
      refine ⟨i :: w, ?_⟩
      rw [letters_cons, hw, Finsupp.single_add]
      ac_rfl

private theorem coeff_word (f : MvPowerSeries ι L) (w : List ι) (a : ι →₀ ℕ) :
    coeff a (word (fun i => (jetPartial i).toLinearMap) w f) = 0 ↔
      coeff (a + letters w) f = 0 := by
  induction w generalizing a with
  | nil => simp [letters]
  | cons i w ih =>
    change coeff a (pderiv i (word (fun j => (jetPartial j).toLinearMap) w f)) = 0 ↔ _
    rw [coeff_pderiv, mul_eq_zero, or_iff_left (Nat.cast_add_one_ne_zero _), ih,
      letters_cons, add_assoc]

/-- No derivatives of order equal to the cutoff are needed. -/
theorem partials_iff_coeff (f : MvPowerSeries ι L) (n : ℕ) :
    (∀ w : List ι, w.length < n →
      constantCoeff (word (fun i => (jetPartial i).toLinearMap) w f) = 0) ↔
    ∀ d : ι →₀ ℕ, d.degree < n → coeff d f = 0 := by
  have test (w : List ι) := coeff_word f w 0
  simp only [coeff_zero_eq_constantCoeff, zero_add] at test
  constructor
  · intro h d hd
    obtain ⟨w, rfl⟩ := letters_surjective d
    rw [degree_letters] at hd
    exact (test w).mp (h w hd)
  · intro h w hw
    exact (test w).mpr (h _ (by rwa [degree_letters]))

end SectionConjecture.LogBound.PeriodFlags
