import SectionConjecture.LogBound.JetHeight.Comparison

/-!
# Transport of the Taylor data under a partial coefficient condition

Use the same tuple in the equations and the Taylor matrix at a receiver in §12.
-/

namespace SectionConjecture.LogBound.MarkedAgreement

noncomputable section

open JetHeight

variable {k L σ τ : Type} [Field k] [Field L]
  (ψ φ : k →+* L) (x : σ → k) (z : σ → L) (p : τ → MvPolynomial σ k)
  (hc : ∀ j, MvPolynomial.map ψ (p j) = MvPolynomial.map φ (p j)) (hz : ψ ∘ x = z)

include hc hz in
/-- Transport of the entire Taylor matrix only needs agreement
on the equation coefficients. The centre itself moves. -/
theorem taylor_eq (d : ℕ) :
    (matrix d (algebraMap k k) x p).map ψ = matrix d φ z p := by
  have h : (matrix d (algebraMap k k) x p).map ψ = matrix d ψ (ψ ∘ x) p :=
    JetHeight.map_matrix d ψ (algebraMap k k) x p
  rw [h, hz]
  ext j m
  simp only [matrix, Matrix.of_apply, hc]

include hc hz in
/-- Every transported equation vanishes at this same centre. -/
theorem zero_eq [Algebra k L] (he : φ = algebraMap k L)
    (h : ∀ j, MvPolynomial.aeval x (p j) = 0) (j : τ) :
    MvPolynomial.aeval z (p j) = 0 := by
  subst φ z
  have hv := congrArg ψ (h j)
  rw [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.map_eval₂Hom, map_zero] at hv
  change MvPolynomial.eval₂ ψ (ψ ∘ x) (p j) = 0 at hv
  change MvPolynomial.eval₂ (algebraMap k L) (ψ ∘ x) (p j) = 0
  rw [MvPolynomial.eval₂_eq_eval_map, ← hc, MvPolynomial.eval_map]
  exact hv

end
end SectionConjecture.LogBound.MarkedAgreement
