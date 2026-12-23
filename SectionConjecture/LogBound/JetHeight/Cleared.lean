import SectionConjecture.LogBound.JetHeight.Family

/-!
# Clearing the rows before computing Taylor heights

Lemma 12.2 (`lem:equations`) uses integral rows. Count the entire
power of the fixed denominator in the expression for each row.
The constants then depend on the fixed system and the row count,
with linear dependence on both the input height and the expression
size.
-/

open MvPolynomial Real OAI.NumberTheory.Transcendence.Arith

namespace SectionConjecture.LogBound.JetHeight

open Complexity

noncomputable section

variable {k σ τ : Type} [Field k] [CharZero k]

variable {N m : ℕ} {w : σ → ℕ} {S : Set k} {p : MvPolynomial σ k}

omit [CharZero k] in
/-- Each factor in the common power is counted once. -/
theorem const_power (hN : 0 < N) {x : k} (hx : x ∈ S) :
    Built S w (C (x ^ N)) N 0 := by
  induction N, hN using Nat.le_induction with
  | base => simpa using (Built.const (w := w) hx)
  | succ n _ ih =>
    rw [pow_succ, map_mul]
    exact ih.mul (.const hx)

variable (G : Ground S)

/-- The constants together with a single common denominator. -/
def pool : Set k := insert (G.den : k) S

/-- The common multiplier adds at most N leaves to each row. -/
theorem cleared (hp : Built S w p N m) :
    Built (Set.range (Subtype.val : pool G → k)) w (G.clear N p) (N + N) m := by
  rw [Subtype.range_val]
  have hd : (G.den : k) ∈ pool G := Set.mem_insert _ _
  simpa only [zero_add, Ground.clear] using
    (const_power hp.pos hd).mul (hp.enlarge (Set.subset_insert _ _))

/-- Dependence on the number of equations including multiples and
on the height of the fixed constants. -/
def factor (b a : ℝ) := b ^ 2 + (1 + b) * 4 * (1 + log 2 + a)

/-- The constant in the joint estimate is nonnegative. -/
theorem factor_nonneg {b a : ℝ} (hb : 0 ≤ b) (ha : 0 ≤ a) : 0 ≤ factor b a := by
  have : 0 ≤ log 2 := log_nonneg (by norm_num)
  unfold factor
  positivity

/-- Collect the row count and fixed heights into the constant. -/
theorem absorb {b n a z : ℝ} (hb : 0 ≤ b) (hn : 1 ≤ n) (ha : 0 ≤ a) (hz : 0 ≤ z) :
    b ^ 2 + (1 + b) * ((n + n) * 2 * (log 2 + (a + z))) ≤ factor b a * n * (1 + z) := by
  have hl : 0 ≤ log 2 := log_nonneg (by norm_num)
  have hc : log 2 + (a + z) ≤ (1 + log 2 + a) * (1 + z) := by
    linarith only [mul_nonneg (add_nonneg hl ha) hz]
  have hn' : 1 ≤ n * (1 + z) := one_le_mul_of_one_le_of_one_le hn (by linarith)
  have h₁ := mul_le_mul_of_nonneg_left hn' (sq_nonneg b)
  have h₂ := mul_le_mul_of_nonneg_left hc (show 0 ≤ (1 + b) * (n * 4) by positivity)
  unfold factor
  linarith only [h₁, h₂]

variable {L : Type} [Field L] [CharZero L] [Algebra.IsAlgebraic ℚ L]

/-- Estimate after clearing, with the same factor for all levels,
centres, extension fields and jet orders of a fixed list length. -/
theorem cleared_bound [Finite σ] [Finite τ] (hS : S.Finite)
    {q : τ → MvPolynomial σ k} (hq : ∀ j, Built S w (q j) N m) (hN : 0 < N)
    (f : k →+* L) (z : σ → L) (d : ℕ) :
    affineHeight (joint (matrix d f z (G.clear N ∘ q))) ≤
      factor (Nat.card τ) (affineHeight (Subtype.val : pool G → k)) * N * (1 + affineHeight z) := by
  have hf : (Set.range (Subtype.val : pool G → k)).Finite := by
    rw [Subtype.range_val]
    exact hS.insert _
  refine (matrix_bound hf (fun i => cleared G (hq i)) f z d).trans ?_
  push_cast
  exact absorb (Nat.cast_nonneg _) (by exact_mod_cast hN)
    (affineHeight_nonneg _) (affineHeight_nonneg _)

end
end SectionConjecture.LogBound.JetHeight
