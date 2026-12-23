import SectionConjecture.LogBound.Complexity.Rational
import SectionConjecture.LogBound.JetHeight.Coefficients

/-!
# Taylor coefficients over variable fields

The coordinates of the centre are counted as additional constants
in the translated polynomials of Lemma 12.2 (`lem:equations`).
The initial constants and their affine height stay fixed after
any extension of the coefficient field. This argument also controls
ordinary evaluation by taking the constant term.
-/

open MvPolynomial Real OAI.NumberTheory.Transcendence.Arith

namespace SectionConjecture.LogBound.JetHeight

open Complexity

noncomputable section

variable {k σ τ : Type} [Field k]

variable {L : Type} [Field L] {N m : ℕ} {w : σ → ℕ}

/-- Write the variables as displacements from z. -/
def shift (z : σ → L) : MvPolynomial σ L →ₐ[L] MvPolynomial σ L :=
  aeval fun j => X j + C (z j)

/-- One copy of the variable and one copy of its centre replace
each variable leaf of the expression. -/
theorem translated {x : τ → k} {p : MvPolynomial σ k}
    (hp : Built (Set.range x) w p N m) (f : k →+* L) (z : σ → L) :
    Built (Set.range (Sum.elim (f ∘ x) z)) 0 (shift z (MvPolynomial.map f p)) (N * 2) 0 := by
  have hs : f '' Set.range x ⊆ Set.range (Sum.elim (f ∘ x) z) := by
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    exact ⟨.inl j, rfl⟩
  have hv (j : σ) : Built (Set.range (Sum.elim (f ∘ x) z)) 0
      (X j + C (z j)) 2 (w j * 0) := by
    rw [mul_zero]
    have hz : z j ∈ Set.range (Sum.elim (f ∘ x) z) := ⟨.inr j, rfl⟩
    exact Built.add (.var j) (.const hz)
  simpa only [mul_zero, shift] using
    ((hp.map f).enlarge hs).compose (by decide : 1 ≤ 2) _ hv

variable [CharZero k] [CharZero L] [Algebra.IsAlgebraic ℚ L]

/-- A joint bound for coefficients indexed by arbitrary pairs
of rows and multi-indices, valid even after scalar extension. -/
theorem shifted [Finite σ] {ι : Type} {x : τ → k} (hx : (Set.range x).Finite)
    {p : ι → MvPolynomial σ k} (hp : ∀ i, Built (Set.range x) w (p i) N m)
    (f : k →+* L) (z : σ → L) (d : ι → σ →₀ ℕ) :
    affineHeight (fun i => AddMonoidAlgebra.coeff (shift z (MvPolynomial.map f (p i))) (d i)) ≤
      (N : ℝ) * 2 * (log 2 + (affineHeight x + affineHeight z)) := by
  have ha : (Set.range (f ∘ x)).Finite := by
    rw [Set.range_comp]
    exact hx.image f
  have hb := Set.finite_range z
  have hc : (Set.range (Sum.elim (f ∘ x) z)).Finite := by
    rw [Set.Sum.elim_range]
    exact ha.union hb
  refine (coefficients hc (fun i => translated (hp i) f z) d).trans ?_
  push_cast
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add le_rfl
  refine (affineHeight_sumElim_le ha hb).trans ?_
  rw [show f ∘ x = fun i => f (x i) from rfl, affineHeight_map]

end
end SectionConjecture.LogBound.JetHeight
