import SectionConjecture.LogBound.RationalJets.Codimension
import SectionConjecture.LogBound.Equations.Common

/-!
# All coefficient embeddings of the extended polynomial list

Lemma 12.2 (`lem:equations`). The polynomials are chosen over
the original field. They work for all specializations where the
chosen denominators stay nonzero.
-/

namespace SectionConjecture.LogBound.RationalJets

noncomputable section

open MvPolynomial Module
open Equations.Jet Equations.Jet.Ambient Division.Evaluation

variable {σ τ κ ρ : Type} {i R : ℕ}

variable {k L : Type} [Field k] [Field L] [Algebra k L]
  {P : Data k σ τ} {x : σ → L} {y : τ → L} {f : κ → MvPolynomial σ k}

/-- Dimension remaining after taking all multiples of the chosen
equations and applying a single embedding to the full matrix. -/
def remaining (i R : ℕ) (e : L →+* ℂ) (x : σ → L) (f : κ → MvPolynomial σ k) : ℕ :=
  finrank ℂ (Space ℂ σ (i + 1)) - finrank ℂ (images (i + 1) e x (equations R f))

/-- Embedding the original equations first gives the same dimension. -/
theorem remaining_eq (i R : ℕ) (e : L →+* ℂ) (x : σ → L) (f : κ → MvPolynomial σ k) :
    remaining i R e x f =
      defect i R (e ∘ x) (MvPolynomial.map (e.comp (algebraMap k L)) ∘ f) := by
  suffices images (i + 1) e x (equations R f) =
      Ambient.span (i + 1) R (e ∘ x) (MvPolynomial.map (e.comp (algebraMap k L)) ∘ f) by
    rw [remaining, defect, this]
  unfold images Ambient.span
  congr 2
  funext j
  rw [equations, map_mul, map_monomial, map_one]
  rfl

namespace Data

/-- Apply the same coefficient embedding to numerator and denominator. -/
def transport (P : Data k σ τ) (φ : k →+* ℂ) : Data ℂ σ τ :=
  ⟨MvPolynomial.map φ ∘ P.num, MvPolynomial.map φ ∘ P.den⟩

/-- Graph equations commute with coefficient transport. -/
theorem over_graph (P : Data k σ τ) (φ : k →+* ℂ) (f : κ → MvPolynomial σ k) :
    MvPolynomial.map φ ∘ P.graph f = (P.transport φ).graph (MvPolynomial.map φ ∘ f) := by
  funext j
  cases j <;> simp only [graph, transport, Function.comp_apply, Sum.elim_inl, Sum.elim_inr,
    map_sub, map_mul, map_rename, map_X]

/-- Every coefficient embedding sees the same rank deficit as its
restriction to the old variables. -/
theorem remaining_eq [Finite σ] [Finite τ] (hf : ∀ j, aeval x (f j) = 0)
    (hx : P.Defined x) (hy : P.Solves x y) (e : L →+* ℂ) (hr : i + 1 ≤ R) :
    remaining i R e (Sum.elim x y) (P.graph f) = remaining i R e x f := by
  have h : e ∘ Sum.elim x y = Sum.elim (e ∘ x) (e ∘ y) := by
    funext j
    cases j <;> rfl
  rw [RationalJets.remaining_eq, RationalJets.remaining_eq, over_graph, h]
  apply Data.defect_eq _ _ _ hr
  · intro j
    rw [Function.comp_apply, Equations.Relations.System.evaluate, hf, map_zero]
  · intro j
    simp only [transport, Function.comp_apply, Equations.Relations.System.evaluate]
    exact (hx j).map e
  · intro j
    simp only [transport, Function.comp_apply, Equations.Relations.System.evaluate]
    rw [← map_mul, hy j]

end Data

end
end SectionConjecture.LogBound.RationalJets
