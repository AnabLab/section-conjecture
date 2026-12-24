import SectionConjecture.LogBound.CalibratedSides.Steady
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.SheetBounds

/-!
# The external amplitude before choosing representatives

Section 21, [M, K.3]. The amplitude uses the width of the
two alphabets and the macro scale of the same thermal input.
-/

namespace SectionConjecture.LogBound.CalibratedSides

noncomputable section

open OAI.Analysis.Harmonic
open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Circuit Presentation CAT HodgeBounds HodgeBounds.DiagramBounds
open Filter MeasureTheory
open scoped Alphabet Topology

variable [Digit] [OriginalSpaceLaws] {F : ThermalInput} [F.Policy]
    [Fact (FlagTests.FlagTemplateLaws F.C)]
    {r : F.SynchronizedShift F.A} {s : Study r}
    {b : Study.Cast r} {θ : Torus} {A η δ : ℝ}


/-- Both sides of the partition are digit alphabets, including
when one of them consists of a single point. -/
theorem factors (s : Study r) :
    PeriodBounds.Alphabet s.L ∧ PeriodBounds.Alphabet s.H := by
  have h := Nat.card_congr s.partition
  rw [Nat.card_prod] at h
  constructor
  · exact PeriodBounds.Alphabet.of_dvd (Y := s.X) (by rw [h]; exact dvd_mul_right ..)
  · exact PeriodBounds.Alphabet.of_dvd (Y := s.X) (by rw [h]; exact dvd_mul_left ..)

/-- Total width of the partition in the unnormalized units
of the rectangular test. -/
theorem widths (s : Study r) : width s.X = width s.L + width s.H := by
  obtain ⟨hl, hh⟩ := factors s
  exact (width_congr s.partition).trans (width_prod _ _)

/-- The external profile is exactly independent of the number
of replicas. Only the macroscopic units change. -/
theorem amplitude (s : Study r) (hk : 1 < F.k) (hl : 0 ≤ s.J) (hh : 0 ≤ s.J')
    (n : ℕ) :
    s.amp n ^ 2 * Real.log F.k = s.J ^ 2 * width s.L + s.J' ^ 2 * width s.H := by
  rw [Study.amp, TorchScene.amp, div_pow, F.stepRead_sq_zero n s.partition hl hh,
    F.mac_unit, mul_pow, Real.sq_sqrt (Real.log_pos hk).le]
  have hu := (F.unit_pos n).ne'
  have ht := (Real.log_pos hk).ne'
  field_simp

/-- A width bound gives a common macro bound on every cast,
even before intersecting the finite lists of tests. -/
theorem bound {R : ℝ} (hk : 1 < F.k) (hl : 0 ≤ s.J) (hh : 0 ≤ s.J')
    (h : width s.X ≤ R * Real.log F.k)
    (ha : 0 ≤ A) (hb : max (s.J ^ 2) (s.J' ^ 2) * R ≤ A ^ 2) (n : ℕ) :
    s.amp n ≤ A := by
  apply le_of_sq_le_sq _ ha
  apply le_of_mul_le_mul_right _ (Real.log_pos hk)
  rw [amplitude s hk hl hh]
  rw [widths] at h
  let M := max (s.J ^ 2) (s.J' ^ 2)
  calc
    _ ≤ M * width s.L + M * width s.H := add_le_add
      (mul_le_mul_of_nonneg_right (le_max_left ..) (width_nonneg _))
      (mul_le_mul_of_nonneg_right (le_max_right ..) (width_nonneg _))
    _ = M * (width s.L + width s.H) := (mul_add ..).symm
    _ ≤ M * (R * Real.log F.k) :=
      mul_le_mul_of_nonneg_left h ((sq_nonneg _).trans (le_max_left ..))
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hb (Real.log_pos hk).le

end
end SectionConjecture.LogBound.CalibratedSides
