import SectionConjecture.LogBound.Complexity.Integral
import SectionConjecture.LogBound.Complexity.Mass

/-!
# Uniform archimedean coefficient bounds

In Lemma 12.2 choose one bound for the finite set of constants over
every embedding of their number field. The logarithm of the coefficient
ℓ¹ norm of each cleared polynomial, floored at zero, is at most
a fixed constant times the number of leaves.
-/

open MvPolynomial

namespace SectionConjecture.LogBound.Complexity

noncomputable section

namespace Ground

variable {k σ : Type} [Field k] [CharZero k] {S : Set k} (G : Ground S)
  {w : σ → ℕ} {p : MvPolynomial σ k} {N m : ℕ}

include G in
/-- One bound on the constants for all embeddings. The ambient
field k need not be finite over ℚ. -/
theorem uniform (hS : S.Finite) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (e : k →+* ℂ) (x : k), x ∈ S → NumberField.place e x ≤ B := by
  have : Finite S := hS.to_subtype
  have : FiniteDimensional ℚ G.field := G.finite
  let f (j : S × (G.field →ₐ[ℚ] ℂ)) := ‖j.2 ⟨j.1.val, G.contains j.1.property⟩‖
  obtain ⟨M, hM⟩ := Finite.exists_le f
  refine ⟨max 1 M, le_max_left _ _, ?_⟩
  intro e x hx
  exact (hM (⟨x, hx⟩, e.toRatAlgHom.comp G.field.val)).trans (le_max_right _ _)

/-- Cost of clearing the coefficients at a single place. -/
theorem mass_clear (v : AbsoluteValue k ℝ) :
    mass v (G.clear N p) = v (G.den : k) ^ N * mass v p := by
  unfold mass
  rw [G.support, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [G.coeff, map_mul, map_pow]

/-- The coefficient norm after clearing all the denominators. -/
theorem mass_bound (hp : Built S w p N m) (e : k →+* ℂ)
    {B : ℝ} (hb : 1 ≤ B) (hs : ∀ x ∈ S, NumberField.place e x ≤ B) :
    mass (NumberField.place e) (G.clear N p) ≤ (G.den * (2 * B)) ^ N := by
  have he : NumberField.place e (G.den : k) = (G.den : ℝ) := by
    change ‖e (G.den : k)‖ = _
    rw [map_natCast, Complex.norm_natCast]
  rw [mass_clear, he, mul_pow]
  exact mul_le_mul_of_nonneg_left (hp.expansion.some.bound _ _ hb hs) (by positivity)

/-- A single constant handles every polynomial over S, at every
embedding, including zero polynomials. -/
theorem log_bound (hS : S.Finite) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {τ : Type} {u : τ → ℕ} {f : MvPolynomial τ k} {a b : ℕ},
      Built S u f a b → ∀ e : k →+* ℂ,
        Real.log (max 1 (mass (NumberField.place e) (G.clear a f))) ≤ a * C := by
  obtain ⟨B, hb, hs⟩ := G.uniform hS
  have hd : 1 ≤ (G.den : ℝ) := by exact_mod_cast G.pos
  have ht : 1 ≤ (G.den : ℝ) * (2 * B) :=
    one_le_mul_of_one_le_of_one_le hd (one_le_mul_of_one_le_of_one_le (by norm_num) hb)
  refine ⟨_, Real.log_nonneg ht, ?_⟩
  intro τ u f a b hf e
  rw [← Real.log_pow]
  apply Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  exact max_le (one_le_pow₀ ht) (G.mass_bound hf e hb (hs e))

end Ground

end
end SectionConjecture.LogBound.Complexity
