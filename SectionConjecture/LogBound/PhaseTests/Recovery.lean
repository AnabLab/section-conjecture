import SectionConjecture.LogBound.Flags.Windows
import SectionConjecture.LogBound.PhaseTests.Averages
import SectionConjecture.LogBound.PhaseTests.Expression

/-!
# The mean over markings and windows

Equation (21.4) (`eq:mean5`) and the use in §23.8. Work at a fixed
cloud limit. A row can label a lift and marking together. Apply the
same isometry to the window and the comparison points if needed.
-/

open Filter Topology MeasureTheory UnitAddTorus

namespace SectionConjecture.LogBound.Flags.PhaseTests

noncomputable section

/-- One calculation at a successful replica. The phases include the
initial angle. No independence between different rows is required.
The two arrays are compared on the same register in each row. -/
structure Windows (d n : ℕ) where
  rows : ℕ
  count : ℕ
  rows_pos : 0 < rows
  count_pos : 0 < count
  index : Fin n ≃ Fin rows × Fin count
  X : Fin rows → Type
  Y : Fin rows → Fin count → Type
  [arrayMetric : ∀ j, PseudoMetricSpace (X j)]
  [windowMetric : ∀ j i, PseudoMetricSpace (Y j i)]
  actual : ∀ j, UnitAddTorus (Fin d) → X j
  disk : ∀ j, UnitAddTorus (Fin d) → X j
  window : ∀ j i, X j → Y j i
  centre : ∀ j i, Y j i
  target : ∀ j i, Y j i
  continuous_actual : ∀ j, Continuous (actual j)
  continuous_disk : ∀ j, Continuous (disk j)
  continuous_window : ∀ j i, Continuous (window j i)
  contract : ∀ j a b, meanSq (fun i => dist (window j i a) (window j i b)) ≤ dist a b ^ 2

attribute [instance] Windows.arrayMetric Windows.windowMetric

namespace Windows

variable {d n : ℕ} (W : Windows d n)

/-- Boundary error after the sampled-array identity of Lemma 21.3. -/
def boundary (w : UnitAddTorus (Fin d)) (j : Fin W.rows) :=
  dist (W.actual j w) (W.disk j w)

/-- Error of recovery of the disk centre in one row. -/
def inner (j : Fin W.rows) (w : UnitAddTorus (Fin d)) (i : Fin W.count) :=
  dist (W.window j i (W.disk j w)) (W.centre j i)

/-- Endpoint error in the order used for the readings. -/
def error (w : UnitAddTorus (Fin d)) (a : Fin n) :=
  let j := (W.index a).1
  let i := (W.index a).2
  dist (W.window j i (W.actual j w)) (W.target j i)

/-- A constant squared allowance survives either finite average in (21.4). -/
private lemma sum_const_sq_le (m : ℕ) (c : ℝ) :
    (∑ _ : Fin m, (m : ℝ)⁻¹ * c ^ 2) ≤ c ^ 2 := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
  exact mul_le_of_le_one_left (sq_nonneg _) mul_inv_le_one

/-- Finite Minkowski with the uniform centre allowance of addendum Lemma 19. -/
private lemma rms_le_add_const {x y z : Fin n → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hx : ∀ i, 0 ≤ x i) (h : ∀ i, x i ≤ y i + z i + c) :
    rms x ≤ rms y + rms z + c := by
  calc
    rms x ≤ rms (y + z + fun _ => c) := by
      apply Real.sqrt_le_sqrt
      exact Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hx i) (h i) 2) (by positivity)
    _ ≤ rms (y + z) + rms (fun _ : Fin n => c) := rms_add _ _
    _ ≤ rms y + rms z + c :=
      add_le_add (rms_add _ _) ((Real.sqrt_le_left hc).2 (sum_const_sq_le n c))

/-- The uniform RMS in (21.4) can be taken over windows and then rows. -/
private lemma rms_rows (a : Fin n → ℝ) :
    rms a = rms (fun j => rms fun i => a (W.index.symm (j, i))) := by
  have hn : (n : ℝ) = (W.rows : ℝ) * W.count := by
    have h := Fintype.card_congr W.index
    simp only [Fintype.card_prod, Fintype.card_fin] at h
    exact_mod_cast h
  apply congrArg Real.sqrt
  simp only [meanSq, rms_sq, ← Finset.mul_sum, hn, mul_inv, mul_assoc]
  rw [← Equiv.sum_comp W.index.symm (fun k => a k ^ 2), Fintype.sum_prod_type]

/-- Apply (21.2) inside each row before averaging over markings in (21.4). -/
private lemma rms_error_le {c : ℝ} (hc : 0 ≤ c)
    (third : ∀ j i, dist (W.centre j i) (W.target j i) ≤ c) (w : UnitAddTorus (Fin d)) :
    rms (W.error w) ≤ rms (W.boundary w) + rms (fun j => rms (W.inner j w)) + c := by
  rw [W.rms_rows]
  refine rms_le_add_const hc (fun _ => Real.sqrt_nonneg _) ?_
  intro j
  let D := fun i => dist (W.window j i (W.actual j w)) (W.window j i (W.disk j w))
  have hD : rms D ≤ W.boundary w j :=
    (Real.sqrt_le_left dist_nonneg).2 (W.contract j (W.actual j w) (W.disk j w))
  refine le_trans (b := rms D + rms (W.inner j w) + c) ?_
    (add_le_add (add_le_add hD le_rfl) le_rfl)
  refine rms_le_add_const hc (fun _ => dist_nonneg) ?_
  intro i
  rw [error, Equiv.apply_symm_apply]
  exact (dist_triangle4 _ (W.window j i (W.disk j w)) (W.centre j i) _).trans
    (add_le_add le_rfl (third j i))

/-- Finite RMS averaging in (21.4) preserves continuity in the phases. -/
private lemma continuous_rms {f : UnitAddTorus (Fin d) → Fin n → ℝ}
    (hf : ∀ i, Continuous fun w => f w i) : Continuous fun w => rms (f w) := by
  unfold rms meanSq
  exact (continuous_finsetSum _ fun i _ => continuous_const.mul ((hf i).pow 2)).sqrt

/-- The recovery error in one row of addendum Lemma 19 is continuous. -/
private lemma continuous_inner_rms (j : Fin W.rows) :
    Continuous fun w => rms (W.inner j w) :=
  continuous_rms fun i =>
    ((W.continuous_window j i).comp (W.continuous_disk j)).dist continuous_const

/-- Average hypothesis (iii) of addendum Lemma 19 over the rows. -/
private lemma integral_inner_le {o : ℝ}
    (second : ∀ j, (∫ w, meanSq (W.inner j w) ∂law d) ≤ o ^ 2) :
    (∫ w, meanSq (fun j => rms (W.inner j w)) ∂law d) ≤ o ^ 2 := by
  have hi : ∀ j ∈ Finset.univ, Integrable
      (fun w => (W.rows : ℝ)⁻¹ * rms (W.inner j w) ^ 2) (law d) := by
    intro j _
    exact (((W.continuous_inner_rms j).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).const_mul _
  unfold meanSq
  rw [integral_finsetSum _ hi]
  refine (Finset.sum_le_sum ?_).trans (sum_const_sq_le W.rows o)
  intro j _
  rw [integral_const_mul]
  simp only [rms_sq]
  exact mul_le_mul_of_nonneg_left (second j) (by positivity)

/-- Express the mean square in (21.4) via the phase norm of the finite RMS. -/
private lemma lpNorm_rms_le_iff {f : UnitAddTorus (Fin d) → Fin n → ℝ}
    (hf : Continuous fun w => rms (f w)) {b : ℝ} (hb : 0 ≤ b) :
    lpNorm (fun w => rms (f w)) 2 (law d) ≤ b ↔ (∫ w, meanSq (f w) ∂law d) ≤ b ^ 2 := by
  rw [lpNorm_two_le_iff_integral_sq_le hf.aestronglyMeasurable hb]
  simp only [rms_sq]

/-- Equation (21.4) (`eq:mean5`), addendum Lemma 19. Use (21.2)
before summing over rows and use Minkowski over phases, rows and
windows together. The recovery allowance `o` includes the inner
oscillation and the error of innovation. -/
theorem recovery {b o c : ℝ} (hb : 0 ≤ b) (ho : 0 ≤ o) (hc : 0 ≤ c)
    (first : (∫ w, meanSq (W.boundary w) ∂law d) ≤ b ^ 2)
    (second : ∀ j, (∫ w, meanSq (W.inner j w) ∂law d) ≤ o ^ 2)
    (third : ∀ j i, dist (W.centre j i) (W.target j i) ≤ c) :
    (∫ w, meanSq (W.error w) ∂law d) ≤ (b + o + c) ^ 2 := by
  let F := fun w => rms (W.boundary w)
  let G := fun w => rms (fun j => rms (W.inner j w))
  have hF : Continuous F :=
    continuous_rms fun j => (W.continuous_actual j).dist (W.continuous_disk j)
  have hG : Continuous G := continuous_rms W.continuous_inner_rms
  have hE : Continuous fun w => rms (W.error w) :=
    continuous_rms fun _ =>
      ((W.continuous_window _ _).comp (W.continuous_actual _)).dist continuous_const
  have mF : MemLp F 2 (law d) := hF.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have mG : MemLp G 2 (law d) := hG.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have boundF : lpNorm F 2 (law d) ≤ b := (lpNorm_rms_le_iff hF hb).2 first
  have boundG : lpNorm G 2 (law d) ≤ o := (lpNorm_rms_le_iff hG ho).2 (W.integral_inner_le second)
  have boundC : lpNorm (fun _ => c) 2 (law d) ≤ c := by
    simp [Measure.real, Real.norm_of_nonneg hc]
  apply (lpNorm_rms_le_iff hE (add_nonneg (add_nonneg hb ho) hc)).1
  calc
    lpNorm (fun w => rms (W.error w)) 2 (law d) ≤ lpNorm (F + G + fun _ => c) 2 (law d) := by
      apply lpNorm_mono_real ((mF.add mG).add (memLp_const c))
      intro w
      rw [Real.norm_of_nonneg (show 0 ≤ rms (W.error w) from Real.sqrt_nonneg _)]
      exact W.rms_error_le hc third w
    _ ≤ lpNorm (F + G) 2 (law d) + lpNorm (fun _ => c) 2 (law d) :=
      lpNorm_add_le (mF.add mG) (by norm_num)
    _ ≤ b + o + c :=
      add_le_add ((lpNorm_add_le mF (by norm_num)).trans (add_le_add boundF boundG)) boundC

end Windows
end

end SectionConjecture.LogBound.Flags.PhaseTests
