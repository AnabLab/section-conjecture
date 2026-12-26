import SectionConjecture.LogBound.Equations.Ambient

/-!
# Point jet dimensions under renaming

Trrank 8–40 and 235–268, Lemma 17.1. The ambient point rank at each order
depends only on the number of independent point coordinates.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.Equations.Jet.Ambient

open MvPolynomial

/-- Renaming independent displacement variables transports the power of their
ideal, and hence the whole point jet space of Lemma 17.1. -/
noncomputable def renameEquiv (k : Type) [Field k] {σ τ : Type} (e : σ ≃ τ) (d : ℕ) :
    Space k σ d ≃ₐ[k] Space k τ d := by
  let f := MvPolynomial.renameEquiv k e
  have hf :
      ((f : MvPolynomial σ k →+* MvPolynomial τ k) ∘
        (X : σ → MvPolynomial σ k)) = (X : τ → MvPolynomial τ k) ∘ e := by
    funext j
    exact MvPolynomial.rename_X e j
  have hv : (idealOfVars σ k).map (f : MvPolynomial σ k →+* MvPolynomial τ k) =
      idealOfVars τ k := by
    change Ideal.map (f : MvPolynomial σ k →+* MvPolynomial τ k)
      (Ideal.span (Set.range (X : σ → MvPolynomial σ k))) =
        Ideal.span (Set.range (X : τ → MvPolynomial τ k))
    rw [Ideal.map_span, ← Set.range_comp, hf, Set.range_comp, e.range_eq_univ, Set.image_univ]
  exact Ideal.quotientEquivAlg _ _ f (by rw [Ideal.map_pow, hv])

/-- The ambient point rank used in Lemma 17.1 is the rank in the fixed set
of `m` independent coordinates, at every truncation order. -/
theorem finrank_eq_fin (σ : Type) [Finite σ] {m : ℕ} (hm : Nat.card σ = m) (d : ℕ) :
    Module.finrank ℂ (Space ℂ σ d) = Module.finrank ℂ (Space ℂ (Fin m) d) :=
  (renameEquiv ℂ ((Finite.equivFin σ).trans (finCongr hm)) d).toLinearEquiv.finrank_eq

end SectionConjecture.LogBound.Equations.Jet.Ambient
