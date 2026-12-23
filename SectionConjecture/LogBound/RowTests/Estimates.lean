import SectionConjecture.LogBound.RowTests.Parts
import SectionConjecture.LogBound.RowTests.Budget
import SectionConjecture.LogBound.RowMean.Depth

/-!
# Matching each comparison with its unconditioned allowance

Section 23.5, (23.1)–(23.3). In (23.1) the same estimate
applies with A=1 at infinity and A=k^a at the receiver.
The comparison at p in (23.3) only uses a pointwise upper
bound. The offset in its q also pays for the excess pole.
-/

namespace SectionConjecture.LogBound.RowTests

noncomputable section

open OAI.NumberTheory.Transcendence
open VolumeComparison MeasureTheory
open Filter Topology
open SectionConjecture.LogBound.Volume

open Schanuel.ThermalPrice PeriodBounds PeriodBounds.ExactCosts Arith
open VolumeComparison.Puiseux
open scoped EmbeddingLaw


variable {J K : Type} [Fintype J] [Field K] [NumberField K]
  {e : J → ℕ+} {s : GrowthBudget K e} {d : Level} {N q A : ℝ} {S : J → ℝ}

open RowCost Scales

variable {B : Band} {k u C D Z G L : ℝ} {x : Input B k u}

/-- Conversion of a matched [S] volume bound. Z includes the
conversion from normalized volumes to the test threshold. -/
theorem Estimate.matched {t : Kind} (h : Cap s d N S q)
    (hA : 0 ≤ A) (hZ : 0 ≤ Z) (hD : 0 ≤ D) (hL : L ≤ D * density x t)
    (hq : A * q ≤ G * part x t) (ht : 0 ≤ part x t)
    (hG : D * (5 * Z) * (invoice N * (2 + N)) * G ≤ factor B k u C) :
    Estimate x C L (5 * Z * s.rate d N S A) := by
  have hi := invoice_pos N
  have hn := (Nat.cast_nonneg (α := ℝ) _).trans h.card
  refine ⟨t, D, hD, hL, ?_⟩
  calc
    _ ≤ D * (5 * Z * (invoice N * (2 + N) * (G * part x t))) := by
      apply mul_le_mul_of_nonneg_left _ hD
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (h.rate_le hA).trans (mul_le_mul_of_nonneg_left hq (by positivity))
    _ = D * (5 * Z) * (invoice N * (2 + N)) * G * part x t := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hG ht

/-- Accounting for the sheet condition before exposing the matched
row. Only here does the loss have a growing density factor. -/
theorem Estimate.common (hk : 1 ≤ k) (h : Cap s d N S q) (hA : 0 ≤ A)
    (ha : A ≤ k ^ x.a) (hZ : 0 ≤ Z) (hD : 0 ≤ D) (hL : L ≤ D * (k ^ x.e / x.ρ))
    (hq : q ≤ G * base x)
    (hG : D * (5 * Z) * (invoice N * (2 + N)) * G ≤ factor B k u C) :
    Estimate x C L (5 * Z * s.rate d N S A) := by
  have hp := zero_lt_one.trans_le hk
  have hH := zero_lt_one.trans_le x.height
  apply matched (G := G) (t := .common) h hA hZ hD hL _ _ hG
  · have hq' := (one_div_pos.mpr d.k_pos).le.trans h.step
    exact (mul_le_mul ha hq hq' (by positivity)).trans_eq (by rw [part]; ring)
  · rw [part, base]
    positivity

/-- The complex side of the positive arc term has A=1 and a
bounded density loss. -/
theorem Estimate.complex (hk : 1 ≤ k) (h : Cap s d N S q)
    (hZ : 0 ≤ Z) (hD : 0 ≤ D) (hL : L ≤ D) (hq : q ≤ G * arch B k x.a x.s)
    (hG : D * (5 * Z) * (invoice N * (2 + N)) * G ≤ factor B k u C) :
    Estimate x C L (5 * Z * s.rate d N S 1) := by
  have hp := zero_lt_one.trans_le hk
  apply matched (G := G) (t := .complex) h zero_le_one hZ hD _ _ _ hG
  · simpa only [density, mul_one] using hL
  · simpa only [one_mul, part] using hq
  · rw [part, arch]
    positivity

/-- The pointwise bound can be charged to a constant row,
including at the threshold that will be used for specialization. -/
theorem Estimate.pointwise (hk : 1 ≤ k) (hN : 1 ≤ N) (hZ : 0 ≤ Z)
    (hq : q ≤ G * localBound B k x.a x.s)
    (hG : Z * RowMean.factor N * G ≤ factor B k u C) :
    Estimate x C 1 (Z * (RowMean.factor N * q)) := by
  have hp := zero_lt_one.trans_le hk
  have hn := zero_lt_one.trans_le hN
  have hi := invoice_pos N
  have hr : 0 ≤ RowMean.factor N := by unfold RowMean.factor; positivity
  refine ⟨.receiver, 1, zero_le_one, by simp [density], ?_⟩
  rw [one_mul, ← mul_assoc, part]
  exact (mul_le_mul_of_nonneg_left hq (mul_nonneg hZ hr)).trans
    ((mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right hG
      (by unfold localBound; positivity)))

end
end SectionConjecture.LogBound.RowTests
