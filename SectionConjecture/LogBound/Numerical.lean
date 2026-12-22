import SectionConjecture.LogBound.Requests

/-!
# The last contradiction, draft §§17 and 24

The numerical inequality is kept multiplied by the actual number of requests.
Taking integer powers of a parameter gives a uniform choice of R and d before
knowing the actual active length η. In particular η may depend on the grid.
-/

namespace SectionConjecture.LogBound

open Request

/-- The numerical obstruction in Theorem 17.4 (`thm:short`), before inserting
the closed formula for the mean degree, with the jet constant equal to one. -/
def Obstruction (h d R : ℕ) (η ε : ℝ) : Prop :=
  2 * η * R * count h d ≤ η * weight h d +
    2 * (1 - η) * d * count h d + 2 * η * (R : ℝ) ^ h + ε * count h d

/-- A useful weakened form, valid even if the chosen grid has η = 1. -/
theorem Obstruction.coarse {h d R : ℕ} {η : ℝ} (ho : Obstruction h d R η 1)
    (hn : 0 ≤ η) (hu : η ≤ 1) :
    2 * η * R * count h d ≤ (2 * (d : ℝ) + 1) * count h d + 2 * (R : ℝ) ^ h := by
  have hw : (weight h d : ℝ) ≤ (count h d : ℝ) * d := by exact_mod_cast weight_le h d
  unfold Obstruction at ho
  have w := mul_le_mul_of_nonneg_left hw hn
  have r := mul_le_mul_of_nonneg_right hu (show 0 ≤ (R : ℝ) ^ h by positivity)
  have hdq : 0 ≤ η * d * (count h d : ℝ) := by positivity
  linarith only [ho, w, r, hdq]

/-- There are at least (n^h)^h requests when d = h n^h. Therefore R^h costs
at most n^h per request for R = n^(h+1). -/
theorem jet_cost (h n : ℕ) :
    ((n ^ (h+1) : ℕ) : ℝ) ^ h ≤ ((n ^ h : ℕ) : ℝ) * count h (h * n ^ h) := by
  have hc := box_le_count (h := h) (d := h * n ^ h) (n := n ^ h) le_rfl
  have hnat : (n ^ (h+1)) ^ h ≤ n ^ h * count h (h * n ^ h) := by
    rw [pow_succ, mul_pow, mul_comm]
    exact Nat.mul_le_mul_left _ hc
  exact_mod_cast hnat

/-- §24 (`sec:end6`), choosing the orders. A fixed tolerance of one suffices.
The positive lower bound η₀ must be chosen independently of the orders. -/
theorem choose_orders {h : ℕ} (hh : 0 < h) {η₀ : ℝ} (hη : 0 < η₀) :
    ∃ d R : ℕ, 0 < d ∧ d < R ∧ ∀ η : ℝ, η₀ ≤ η → η ≤ 1 → ¬ Obstruction h d R η 1 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max (h : ℝ) ((2 * h + 3) / (2 * η₀)))
  have hhn : h < n := by exact_mod_cast (max_lt_iff.mp hn).1
  have hn0 : 0 < n := hh.trans hhn
  have hns : 2 * (h : ℝ) + 3 < n * (2 * η₀) :=
    (div_lt_iff₀ (by positivity : 0 < 2 * η₀)).mp (max_lt_iff.mp hn).2
  let d := h * n ^ h
  let R := n ^ (h+1)
  refine ⟨d, R, Nat.mul_pos hh (pow_pos hn0 _), ?_, ?_⟩
  · dsimp [R, d]
    rw [pow_succ, mul_comm]
    exact Nat.mul_lt_mul_of_pos_left hhn (pow_pos hn0 _)
  intro η hlow hu ho
  have hηn := hη.trans_le hlow
  have hsmall := ho.coarse hηn.le hu
  have hpow : 1 ≤ ((n ^ h : ℕ) : ℝ) := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (pow_pos hn0 h).ne')
  have hq : 0 < (count h d : ℝ) := by exact_mod_cast count_pos h d
  have hlarge : 2 * (h : ℝ) + 3 < n * (2 * η) :=
    hns.trans_le (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hbig := mul_lt_mul_of_pos_right hlarge
    (show 0 < ((n ^ h : ℕ) : ℝ) * count h d by positivity)
  have hq' := mul_le_mul_of_nonneg_right hpow hq.le
  have hj : (R : ℝ) ^ h ≤ ((n ^ h : ℕ) : ℝ) * count h d := jet_cost h n
  have hd : (d : ℝ) = (h : ℝ) * ((n ^ h : ℕ) : ℝ) := by rw [← Nat.cast_mul]
  have hR : (R : ℝ) = ((n ^ h : ℕ) : ℝ) * n := by
    unfold R
    rw [pow_succ, Nat.cast_mul]
  rw [hd] at hsmall
  rw [hR] at hsmall hj
  linarith only [hbig, hq', hj, hsmall]

end SectionConjecture.LogBound
