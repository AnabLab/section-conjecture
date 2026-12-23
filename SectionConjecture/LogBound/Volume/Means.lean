import SectionConjecture.LogBound.Volume.Directed

/-!
# Mean increments of the normalized relative laws

Section 22 (`sec:row5`) and §23.7. First take a volume
increment on each member of the actual list. Then take a single
mean for a directed row. Both the tail integral and the full
distance formula commute with this mean.
-/

open OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice
open MeasureTheory Set Filter Topology

namespace SectionConjecture.LogBound.Volume

noncomputable section

open Flags

variable {n : ℕ}

/-- A uniform average of a nonempty list of directed increments. -/
def mean (hn : 0 < n) (f : Fin n → Increment) : Increment where
  F q := ∑ i, (n : ℝ)⁻¹ * (f i).F q
  integrable := integrable_finsetSum _ fun i _ =>
    Integrable.const_mul (f i).integrable _
  nonneg q hq := Finset.sum_nonneg fun i _ =>
    mul_nonneg (by positivity) ((f i).nonneg q hq)
  anti q r hq h := Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left ((f i).anti q r hq h) (by positivity)
  lip q r hq h := by
    calc
      _ ≤ ∑ i, (n : ℝ)⁻¹ * ((f i).F r + (r - q)) := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left ((f i).lip q r hq h) (by positivity)
      _ = _ := by
        have hn' : (n : ℝ) ≠ 0 := by positivity
        simp only [mul_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hn', one_mul]

/-- Average the cutoff integrals at a common threshold. -/
theorem mean_tail (hn : 0 < n) (f : Fin n → Increment) {M : ℝ} (hM : 0 ≤ M) :
    2 * (∫ q in Ioi M, (mean hn f).F q) =
      ∑ i, (n : ℝ)⁻¹ * (2 * ∫ q in Ioi M, (f i).F q) := by
  have hi (i : Fin n) (_ : i ∈ Finset.univ) :
      Integrable (fun q => (n : ℝ)⁻¹ * (f i).F q) (volume.restrict (Ioi M)) :=
    Integrable.const_mul ((f i).integrable.mono_set fun _ h => hM.trans h.le) _
  simp only [mean, integral_finsetSum _ hi, integral_const_mul, Finset.mul_sum,
    mul_left_comm (2 : ℝ)]

/-- Take the whole positive half-line in the formula for the averaged tails. -/
theorem mean_area (hn : 0 < n) (f : Fin n → Increment) :
    (mean hn f).area = ∑ i, (n : ℝ)⁻¹ * (f i).area := by
  simp only [Increment.area, integral_Ici_eq_integral_Ioi]
  exact mean_tail hn f le_rfl

variable {X : Fin n → Type*} [∀ i, Lattice (X i)] [∀ i, Book (X i)]
variable {R : ℝ} (hn : 0 < n) (hR : 0 < R) (x y : ∀ i, X i)

/-- The entire mean tail is just the mean square of the normalized
tail distances. -/
theorem tail_formula [∀ i, Light (X i)] {M : ℝ} (hM : 0 ≤ M) :
    2 * (∫ q in Ioi M, (mean hn (fun i => directed hR (x i) (y i))).F q) =
      meanSq (fun i => tail (x i) (y i) (R * M) / R) := by
  simp only [mean_tail hn _ hM, directed_tail, meanSq]

/-- Exact two-direction formula for each approximating family. -/
theorem distance_formula [∀ i, MetricSpace (X i)] [∀ i, Priced (X i)] :
    meanSq (fun i => dist (x i) (y i) / R) =
      (mean hn (fun i => directed hR (x i) (y i))).area +
      (mean hn (fun i => directed hR (y i) (x i))).area := by
  simp only [mean_area, meanSq, distance_sq hR, mul_add, Finset.sum_add_distrib]

end
end SectionConjecture.LogBound.Volume
