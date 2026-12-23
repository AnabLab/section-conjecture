import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Operations
import Mathlib.FieldTheory.AlgebraicClosure

/-!
# S8a. Heights of monomial vectors

In Masser's Lemma 12 (Compositio Math. 53 (1984), §4) the coefficients of the linear
equations for the auxiliary polynomial are the monomials of total degree `≤ L` in a fixed
tuple `y` of algebraic numbers (the `s_j` and the values `f_i(s_j v)`). The height of
the whole row is then at most `L h(1 : y)`, the Veronese bound: at every place each
monomial is at most `max(1, |y|_v)^L`.

* `Masser.affineHeight_monomials_le`: the bound in a field algebraic over `ℚ`.
* `Masser.affineHeight_monomials_le_complex`: the same for algebraic complex numbers,
  by transport to the relative algebraic closure of `ℚ` in `ℂ` (`affineHeight_map`).
-/

namespace SectionConjecture.Masser

open OAI.NumberTheory.Transcendence Arith Real

section Algebraic

variable {K κ ι : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K] [Fintype κ]

/-- The monomials of total degree `≤ L` in `y` have affine height `≤ L h(1 : y)`. -/
theorem affineHeight_monomials_le (y : κ → K) (L : ℕ) (m : ι → κ →₀ ℕ)
    (hm : ∀ i, (m i).degree ≤ L) :
    affineHeight (fun i => ∏ k, y k ^ m i k) ≤ L * affineHeight y := by
  have fin : (Set.range y).Finite := Set.finite_range y
  refine ((Emb.budget_logsAff fin).mul (Nat.cast_nonneg L)).aff fun v i => ?_
  refine (v.abv_prod_le fun k _ =>
    v.abv_pow_le (v.abv_le_exp_logsAff fin k) (m i k)).trans ?_
  rw [exp_le_exp, ← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (v.logsAff_nonneg fin)
  have hdeg : ∑ k, m i k = (m i).degree := by
    rw [Finsupp.degree_eq_sum]
  exact_mod_cast hdeg ▸ hm i

end Algebraic

section Complex

variable {κ ι : Type*}

/-- The family `y` of algebraic complex numbers, in the algebraic closure of `ℚ` in `ℂ`. -/
noncomputable def toQbar (y : κ → ℂ) (hy : ∀ k, IsAlgebraic ℚ (y k)) :
    κ → algebraicClosure ℚ ℂ :=
  fun k => ⟨y k, (mem_algebraicClosure_iff (F := ℚ)).mpr (hy k)⟩

theorem affineHeight_toQbar (y : κ → ℂ) (hy : ∀ k, IsAlgebraic ℚ (y k)) :
    affineHeight (toQbar y hy) = affineHeight y :=
  (affineHeight_map (algebraicClosure ℚ ℂ).val (toQbar y hy)).symm

/-- `affineHeight_monomials_le` for algebraic complex numbers. -/
theorem affineHeight_monomials_le_complex [Fintype κ] (y : κ → ℂ) (hy : ∀ k, IsAlgebraic ℚ (y k))
    (L : ℕ) (m : ι → κ →₀ ℕ) (hm : ∀ i, (m i).degree ≤ L) :
    affineHeight (fun i => ∏ k, y k ^ m i k) ≤ L * affineHeight y := by
  have h := affineHeight_monomials_le (toQbar y hy) L m hm
  rw [affineHeight_toQbar] at h
  have e : (fun i => ∏ k, y k ^ m i k) =
      fun i => (algebraicClosure ℚ ℂ).val (∏ k, toQbar y hy k ^ m i k) := by
    funext i
    simp [toQbar]
  rw [e, affineHeight_map]
  exact h

end Complex

end SectionConjecture.Masser
