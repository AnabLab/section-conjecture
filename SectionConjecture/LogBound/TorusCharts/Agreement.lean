import SectionConjecture.LogBound.RationalRows.Matrices
import SectionConjecture.LogBound.MarkedAgreement.Taylor

/-!
# Recovering the translated coordinates from a receiver

Lemmas 12.2 and 17.1. A receiver homomorphism need only agree on
the coefficient field. The original scalar tuple and the order-one
list determine the extra variables for every higher jet as well.
-/

namespace SectionConjecture.LogBound.TorusCharts

noncomputable section

open RationalJets RationalRows MvPolynomial MarkedAgreement JetHeight

variable {k L σ τ κ : Type} [Field k] [CharZero k] [Field L] [Algebra k L]
  {P : Data k σ τ} {v : σ ⊕ τ → ℕ} {e r : ℕ} {f : ℕ → κ → MvPolynomial σ k}
  (B : Bound v e (P.graph ∘ f)) (ψ : k →+* L)
  {x : σ → k} {y : τ → k} {w : σ → L} {z : τ → L}

/-- Agreement on coefficients of the cleared order-one list
determines all the added torus entries. The constant monomial
suffices, even when higher minors vanish. -/
theorem agree (hc : ∀ j, MvPolynomial.map ψ (B.rows r 1 j) =
    MvPolynomial.map (algebraMap k L) (B.rows r 1 j))
    (hx : ψ ∘ x = w) (h : ∀ j, aeval (Sum.elim x y) (B.rows r 1 j) = 0)
    (hw : P.Defined w) (hz : P.Solves w z) :
    ψ ∘ Sum.elim x y = Sum.elim w z := by
  have hs : ψ ∘ Sum.elim x y = Sum.elim w (ψ ∘ y) := by
    funext j
    cases j with
    | inl j => exact congrFun hx j
    | inr j => rfl
  have he := zero_eq _ _ _ _ _ hc hs rfl h
  have hv : ∀ j, aeval (Sum.elim w (ψ ∘ y)) (P.graph (f r) j) = 0 :=
    unmultiplied (fun j => (B.ground.vanish_iff _).mp (he j))
  have hy : P.Solves w (ψ ∘ y) :=
    ((Data.holds_iff (P := P) (f := f r) _).mp hv).2
  exact hs.trans (congrArg (Sum.elim w) (hw.unique hy hz))

/-- All vanishing and Taylor identities at the same receiver.
No compatibility with the rest of k is needed. -/
theorem jets (hc : ∀ R j, MvPolynomial.map ψ (B.rows r R j) =
    MvPolynomial.map (algebraMap k L) (B.rows r R j))
    (hx : ψ ∘ x = w) (h : ∀ R j, aeval (Sum.elim x y) (B.rows r R j) = 0)
    (hw : P.Defined w) (hz : P.Solves w z) :
    ψ ∘ Sum.elim x y = Sum.elim w z ∧
    ∀ R, (∀ j, aeval (Sum.elim w z) (B.rows r R j) = 0) ∧
      ∀ a, (matrix a (algebraMap k k) (Sum.elim x y) (B.rows r R)).map ψ =
        matrix a (algebraMap k L) (Sum.elim w z) (B.rows r R) := by
  have hs := agree B ψ (hc 1) hx (h 1) hw hz
  exact ⟨hs, fun R => ⟨zero_eq _ _ _ _ _ (hc R) hs rfl (h R),
    taylor_eq _ _ _ _ _ (hc R) hs⟩⟩

end
end SectionConjecture.LogBound.TorusCharts
