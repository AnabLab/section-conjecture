import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Mv

/-!
# Simultaneous heights of minors in Lemma 12.2

Apply the polynomial determinant estimate of OpenAI/math to
constant polynomials. All minors of size at most b, including
minors of different sizes, can use a common local bound.
-/

open MvPolynomial Real OAI.NumberTheory.Transcendence.Arith

namespace SectionConjecture.LogBound.JetHeight

noncomputable section

variable {k τ : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]

variable {n : ℕ}

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
/-- Determinant bound specialized to a scalar matrix. -/
theorem local_det (v : Emb k) {M : Matrix (Fin n) (Fin n) k} {a : ℝ}
    (h : ∀ i j, v.abv (M i j) ≤ exp a) :
    v.abv M.det ≤ exp (v.arch ((n : ℝ) ^ 2) + n * a) := by
  let C' : k →+* MvPolynomial Unit k := C
  have hc (i j) : ((C'.mapMatrix M) i j).support.card ≤ exp 0 := by
    change ((C (M i j) : MvPolynomial Unit k).support.card : ℝ) ≤ _
    have hd : ((C (M i j) : MvPolynomial Unit k).totalDegree : ℝ) ≤ 0 := by simp
    simpa using card_support_exp hd
  have ha (i j m) : v.abv (coeff m ((C'.mapMatrix M) i j)) ≤ exp a := by
    change v.abv (AddMonoidAlgebra.coeff (C (M i j)) m) ≤ _
    rw [coeff_C]
    split
    · exact h i j
    · rw [map_zero]
      exact (exp_pos _).le
  have he := v.abv_mvCoeff_det_le hc ha 0
  rw [← C'.map_det, Fintype.card_fin] at he
  simpa [C', coeff_C] using he

/-- The simultaneous height inequality. The entries can come
from any finite list, independently of the number of minors. -/
theorem minors {ι : Type} {x : τ → k} (hx : (Set.range x).Finite) {b : ℕ} {r : ι → ℕ}
    (hr : ∀ i, r i ≤ b) (M : ∀ i, Matrix (Fin (r i)) (Fin (r i)) k)
    (h : ∀ i j l, M i j l ∈ Set.range x) :
    affineHeight (fun i => (M i).det) ≤ (b : ℝ) ^ 2 + b * affineHeight x := by
  apply ((Emb.budget_arch (sq_nonneg (b : ℝ))).add
    ((Emb.budget_logsAff hx).mul (Nat.cast_nonneg b))).aff
  intro v i
  have hb : (r i : ℝ) ≤ b := Nat.cast_le.mpr (hr i)
  refine (local_det v (M := M i) (a := v.logsAff x) ?_).trans (exp_le_exp.mpr ?_)
  · intro j l
    obtain ⟨a, ha⟩ := h i j l
    rw [← ha]
    exact v.abv_le_exp_logsAff hx a
  · exact add_le_add (v.arch_mono (pow_le_pow_left₀ (by positivity) hb _))
      (mul_le_mul_of_nonneg_right hb (v.logsAff_nonneg hx))

end
end SectionConjecture.LogBound.JetHeight
