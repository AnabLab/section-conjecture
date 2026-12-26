import SectionConjecture.LogBound.JointPlan.Centres.LogChange
import SectionConjecture.LogBound.JointPlan.Centres.JetSubstitution

/-!
# Cost of converting logarithmic jets

For fixed order and arity, the bounds from trrank 220–227 are polynomial
in one bound for the nonzero ordinary centres, the period and their
inverses. No logarithm of a complex centre enters this estimate.
-/

namespace SectionConjecture.LogBound.JointPlan.Centres

noncomputable section

open Equations.Jet Coding.JetUnit
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {σ : Type} {n : ℕ} {K : ℝ}

/-- Absolute coefficient sum of the truncated series, weighted by a
bound for its argument. -/
def jetSeriesPrice (n : ℕ) (f : PowerSeries ℂ) (K : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), ‖PowerSeries.coeff i f‖ * K ^ i

private theorem jetSeriesPrice_nonneg (n : ℕ) (f : PowerSeries ℂ) (hK : 0 ≤ K) :
    0 ≤ jetSeriesPrice n f K := by
  unfold jetSeriesPrice
  positivity

private theorem scaled_series (f : PowerSeries ℂ) {a b : ℂ}
    (ha : ‖a‖ ≤ K) (hb : ‖b‖ ≤ K) (j : σ) :
    Bound (a • Polynomial.aeval (b • Ambient.delta ℂ σ (n + 1) j)
      (PowerSeries.trunc (n + 1) f)) (K * jetSeriesPrice n f K) := by
  have hc (z : ℂ) (hz : ‖z‖ ≤ K) :
      Bound (algebraMap ℂ (Ambient.Space ℂ σ (n + 1)) z) K := by
    obtain ⟨p, hp, hn⟩ := constant (σ := σ) (d := n + 1) z
    exact ⟨p, hp, hn.trans hz⟩
  have hx := (hc b hb).mul (displacement j)
  rw [mul_one, ← Algebra.smul_def] at hx
  rw [Algebra.smul_def a (Polynomial.aeval (b • Ambient.delta ℂ σ (n + 1) j)
    (PowerSeries.trunc (n + 1) f))]
  apply (hc a ha).mul
  rw [Polynomial.aeval_def, PowerSeries.eval₂_trunc_eq_sum_range]
  have ht (i : ℕ) := (constant (PowerSeries.coeff i f)).mul (hx.pow i)
  unfold Bound at ht
  choose p hp hn using ht
  exact ⟨∑ i ∈ Finset.range (n + 1), p i, by simp only [map_sum, hp],
    (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => hn i)⟩

/-- A common price for one generator in the two directions of the change. -/
def logGeneratorPrice (n : ℕ) (K : ℝ) : ℝ :=
  1 + K * (jetSeriesPrice n (PowerSeries.log ℂ) K +
    jetSeriesPrice n (PowerSeries.exp ℂ - 1) K)

private theorem logGeneratorPrice_one (n : ℕ) (hK : 0 ≤ K) :
    1 ≤ logGeneratorPrice n K :=
  le_add_of_nonneg_right (mul_nonneg hK
    (add_nonneg (jetSeriesPrice_nonneg _ _ hK) (jetSeriesPrice_nonneg _ _ hK)))

/-- Bound both ordinary and reciprocal scales. -/
def unitBound (K : ℝ) (u : ℂˣ) : Prop :=
  ‖u.val‖ ≤ K ∧ ‖u⁻¹.val‖ ≤ K

variable {τ : ℂˣ} {z : σ → Option ℂˣ}

private theorem generator_bounds (ht : unitBound K τ)
    (hz : ∀ j y, z j = some y → unitBound K y) (j : σ) :
    JetBound (logGeneratorPrice n K) (logChange n τ z (Ambient.delta ℂ σ (n + 1) j)) ∧
    JetBound (logGeneratorPrice n K) ((logChange n τ z).symm (Ambient.delta ℂ σ (n + 1) j)) := by
  have hK := (norm_nonneg _).trans ht.1
  rw [logChange_delta, logChange_symm_delta]
  cases he : z j with
  | none =>
    have h := (displacement (d := n + 1) j).jet (logGeneratorPrice_one n hK)
    exact ⟨h, h⟩
  | some y =>
    obtain ⟨hy, hy'⟩ := hz j y he
    constructor
    · apply (scaled_series (PowerSeries.log ℂ) ht.2 hy' j).jet
      exact (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (jetSeriesPrice_nonneg _ _ hK)) hK).trans
          (le_add_of_nonneg_left zero_le_one)
    · apply (scaled_series (PowerSeries.exp ℂ - 1) hy ht.1 j).jet
      exact (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (jetSeriesPrice_nonneg _ _ hK)) hK).trans
          (le_add_of_nonneg_left zero_le_one)

/-- The price of conversion through order `n` on all the output slots. -/
def logChangePrice (σ : Type) [Finite σ] (n : ℕ) (K : ℝ) : ℝ :=
  let D : ℝ := Fintype.card (Low σ (n + 1))
  D * ((D + 1) * logGeneratorPrice n K) ^ n

/-- Both changes satisfy the coefficient estimate in `Conversion.change`
with the same polynomial price (trrank 220–227). -/
theorem logChange_bounds [Finite σ] (ht : unitBound K τ)
    (hz : ∀ j y, z j = some y → unitBound K y) {x : Ambient.Space ℂ σ (n + 1)}
    (hx : JetBound 1 x) :
    JetBound (logChangePrice σ n K) (logChange n τ z x) ∧
    JetBound (logChangePrice σ n K) ((logChange n τ z).symm x) := by
  have h := logGeneratorPrice_one n ((norm_nonneg _).trans ht.1)
  exact ⟨jetBound_of_delta h (logChange n τ z).toAlgHom
      (fun j => (generator_bounds ht hz j).1) hx,
    jetBound_of_delta h (logChange n τ z).symm.toAlgHom
      (fun j => (generator_bounds ht hz j).2) hx⟩

private theorem seriesPrice_le_pow (n : ℕ) (f : PowerSeries ℂ) {K : ℝ} (hK : 1 ≤ K) :
    jetSeriesPrice n f K ≤ jetSeriesPrice n f 1 * K ^ n := by
  unfold jetSeriesPrice
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  simp only [one_pow, mul_one]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hK (Nat.le_of_lt_succ (Finset.mem_range.mp hj))) (norm_nonneg _)

private theorem generatorPrice_le_pow (n : ℕ) {K : ℝ} (hK : 1 ≤ K) :
    logGeneratorPrice n K ≤ logGeneratorPrice n 1 * K ^ (n + 1) := by
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  unfold logGeneratorPrice
  calc
    _ ≤ 1 + K * (jetSeriesPrice n (PowerSeries.log ℂ) 1 * K ^ n +
          jetSeriesPrice n (PowerSeries.exp ℂ - 1) 1 * K ^ n) :=
      add_le_add_right (mul_le_mul_of_nonneg_left
        (add_le_add (seriesPrice_le_pow n _ hK) (seriesPrice_le_pow n _ hK)) hK0) _
    _ = 1 + (jetSeriesPrice n (PowerSeries.log ℂ) 1 +
          jetSeriesPrice n (PowerSeries.exp ℂ - 1) 1) * K ^ (n + 1) := by
      rw [pow_succ]
      ring
    _ ≤ _ := by
      simp only [one_mul, add_mul]
      exact add_le_add_left (one_le_pow₀ hK) _

private theorem changePrice_le_pow (σ : Type) [Finite σ] (n : ℕ) {K : ℝ} (hK : 1 ≤ K) :
    logChangePrice σ n K ≤ logChangePrice σ n 1 * K ^ ((n + 1) * n) := by
  let D : ℝ := Fintype.card (Low σ (n + 1))
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hD : 0 ≤ D := Nat.cast_nonneg _
  have hg : 0 ≤ logGeneratorPrice n K := by
    unfold logGeneratorPrice jetSeriesPrice
    positivity
  change D * ((D + 1) * logGeneratorPrice n K) ^ n ≤
    (D * ((D + 1) * logGeneratorPrice n 1) ^ n) * K ^ ((n + 1) * n)
  calc
    _ ≤ D * ((D + 1) * (logGeneratorPrice n 1 * K ^ (n + 1))) ^ n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (mul_nonneg (by positivity) hg)
        (mul_le_mul_of_nonneg_left (generatorPrice_le_pow n hK) (by positivity)) n) hD
    _ = _ := by
      rw [← mul_assoc (D + 1) (logGeneratorPrice n 1), mul_pow, ← pow_mul, mul_assoc]

/-- Sum of the prices at unit scale over the retained orders. -/
def logChangeConstant (σ : Type) [Finite σ] (R : ℕ) : ℝ :=
  ∑ i : Fin R, logChangePrice σ i.val 1

/-- At every active jet order the cost of the two logarithmic changes is bounded by one
polynomial in the common coordinate and reciprocal bound. The multiplier depends only on
the slots and the fixed cutoff (trrank 220–227). -/
theorem logChangePrice_uniform (σ : Type) [Finite σ] (R : ℕ) {K : ℝ}
    (hK : 1 ≤ K) (i : Fin R) :
    logChangePrice σ i.val K ≤ logChangeConstant σ R * K ^ (R * R) := by
  have h₀ (i : Fin R) : 0 ≤ logChangePrice σ i.val 1 := by
    unfold logChangePrice logGeneratorPrice jetSeriesPrice
    positivity
  have hC : logChangePrice σ i.val 1 ≤ logChangeConstant σ R :=
    Finset.single_le_sum (f := fun j : Fin R => logChangePrice σ j.val 1)
      (fun j _ => h₀ j) (Finset.mem_univ i)
  have he : (i.val + 1) * i.val ≤ R * R :=
    Nat.mul_le_mul (Nat.succ_le_of_lt i.isLt) i.isLt.le
  exact (changePrice_le_pow σ i.val hK).trans
    (mul_le_mul hC (pow_le_pow_right₀ hK he) (pow_nonneg (zero_le_one.trans hK) _)
      ((h₀ i).trans hC))

end
end SectionConjecture.LogBound.JointPlan.Centres
