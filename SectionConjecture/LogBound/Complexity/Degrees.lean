import SectionConjecture.LogBound.Complexity.Expression

/-!
# Degree bounds from polynomial expressions

In Lemma 12.2 the weights will be zero on the group coordinates and
one on the Lie coordinates. Bounding every supported monomial with
these weights controls the *total* degree in all Lie slots together.
-/

open MvPolynomial
open scoped Pointwise

namespace SectionConjecture.LogBound.Complexity

noncomputable section

namespace Built

variable {k σ τ : Type} [Field k] {S : Set k} {w : σ → ℕ} {p : MvPolynomial σ k} {a m : ℕ}

/-- The leaf count bounds total degree. -/
theorem degree (hp : Built S w p a m) : p.totalDegree ≤ a := by
  induction hp with
  | const => simp
  | var => simp
  | add _ _ h g => exact (totalDegree_add _ _).trans (max_le
      (h.trans (Nat.le_add_right _ _)) (g.trans (Nat.le_add_left _ _)))
  | mul _ _ h g => exact (totalDegree_mul _ _).trans (Nat.add_le_add h g)
  | increase _ ha _ ih => exact ih.trans ha

/-- Every supported monomial satisfies the weighted bound. -/
theorem weight (hp : Built S w p a m) {d : σ →₀ ℕ} (hd : d ∈ p.support) :
    Finsupp.weight w d ≤ m := by
  classical
  induction hp generalizing d with
  | @const c _ =>
    by_cases h : c = 0
    · simp [h] at hd
    · rw [support_C, ite_eq_right h, Finset.mem_singleton] at hd
      rw [hd, map_zero]
  | var i =>
    rw [support_X, Finset.mem_singleton] at hd
    rw [hd, Finsupp.weight_single, one_smul]
  | add _ _ h g =>
    rcases Finset.mem_union.mp (support_add hd) with hd | hd
    · exact (h hd).trans (le_max_left _ _)
    · exact (g hd).trans (le_max_right _ _)
  | mul _ _ h g =>
    obtain ⟨i, hi, j, hj, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hd)
    rw [map_add]
    exact Nat.add_le_add (h hi) (g hj)
  | increase _ _ hm ih => exact (ih hd).trans hm

/-- Renaming variables does not increase either cost if weights
do not increase. -/
theorem rename_le (hp : Built S w p a m) (f : σ → τ) {v : τ → ℕ} (hv : ∀ j, v (f j) ≤ w j) :
    Built S v (rename f p) a m := by
  have h := hp.compose (n := 1) (b := 1) (v := v) le_rfl (X ∘ f)
    (fun j => (Built.var (f j)).increase le_rfl (by rw [mul_one]; exact hv j))
  rwa [mul_one, mul_one, ← rename_eq_aeval] at h

/-- The constant 1 from the fixed set. -/
theorem one (h : (1 : k) ∈ S) : Built S w 1 1 0 := by
  simpa only [map_one] using (Built.const (w := w) h)

/-- A monomial multiplier costs only its degree and one constant,
with no additional field of definition. -/
theorem monomial_one (h : (1 : k) ∈ S) (hw : ∀ j, w j ≤ 1) (d : σ →₀ ℕ) :
    Built S w (monomial d 1) (d.degree + 1) d.degree := by
  induction d using Finsupp.induction₂ with
  | zero =>
    rw [monomial_zero', map_one, map_zero]
    exact one h
  | add_single i b d _ _ ih =>
    clear * - h hw ih
    induction b with
    | zero => simpa using ih
    | succ b hb =>
      rw [Finsupp.single_add, ← add_assoc, monomial_add_single, pow_one,
        map_add, Finsupp.degree_single]
      exact (hb.mul (.var i)).increase le_rfl (Nat.add_le_add_left (hw i) _)

/-- Use addition to write a positive integer with the stated cost. -/
theorem natural (h : (1 : k) ∈ S) (D : ℕ) (hd : 0 < D) :
    Built S w (D : MvPolynomial σ k) D 0 := by
  induction D with
  | zero => exact (Nat.not_lt_zero _ hd).elim
  | succ D ih =>
    cases D with
    | zero => rw [Nat.cast_one]; exact one h
    | succ D =>
      rw [Nat.cast_succ]
      exact (ih (Nat.succ_pos _)).add (one h)

/-- Subtraction of 1 uses one fixed constant. -/
theorem sub_one (hp : Built S w p a m) (h : (-1 : k) ∈ S) : Built S w (p - 1) (a + 1) m := by
  simpa only [map_neg, map_one, max_eq_left (Nat.zero_le m), sub_eq_add_neg] using
    hp.add (.const h)

end Built

end
end SectionConjecture.LogBound.Complexity
