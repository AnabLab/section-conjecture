import SectionConjecture.LogBound.RationalJets.Equivalence

/-!
# The codimension is unchanged at every order

Lemma 12.2 (`lem:equations`). Only the presentation changes when
new coordinates are adjoined after the growth exponent is fixed.
-/

namespace SectionConjecture.LogBound.RationalJets

noncomputable section

open MvPolynomial Module
open Equations.Jet Equations.Jet.Ambient Division.Evaluation

variable {σ τ κ ρ : Type} {i R : ℕ}
variable {x : σ → ℂ} {y : τ → ℂ} {f : κ → MvPolynomial σ ℂ}
  {P : Data ℂ σ τ}

/-- Codimension of the Taylor span in the ambient space of jets. -/
def defect (i R : ℕ) (x : σ → ℂ) (f : κ → MvPolynomial σ ℂ) : ℕ :=
  finrank ℂ (Space ℂ σ (i + 1)) - finrank ℂ (Ambient.span (i + 1) R x f)

/-- Taking all monomial multiples of degree less than R suffices
to reach the local algebra through degree i. -/
theorem defect_eq [Finite σ] (hr : i + 1 ≤ R) (x : σ → ℂ) (f : κ → MvPolynomial σ ℂ) :
    defect i R x f = finrank ℂ (Ring i x f) := by
  have := finite σ (i+1)
  rw [defect, centred]
  exact codimension _ _ (nilpotent ℂ σ (i+1)) (member ℂ σ (i+1)) (generators ℂ σ (i+1)) hr

/-- A later choice of any finite family of regular rational functions
does not change the codimension at any of the requested orders.
Both lists consist of genuine polynomials in independent variables. -/
theorem Data.defect_eq [Finite σ] [Finite τ] (hf : ∀ j, aeval x (f j) = 0)
    (hx : P.Defined x) (hy : P.Solves x y) (hr : i + 1 ≤ R) :
    defect i R (Sum.elim x y) (P.graph f) = defect i R x f := by
  obtain ⟨e, _⟩ := Data.graph_iso i hf hx hy
  rw [RationalJets.defect_eq hr, RationalJets.defect_eq hr]
  exact e.toLinearEquiv.finrank_eq.symm

end
end SectionConjecture.LogBound.RationalJets
