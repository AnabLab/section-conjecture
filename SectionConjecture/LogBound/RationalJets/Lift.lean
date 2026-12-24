import SectionConjecture.LogBound.RationalJets.Infinitesimal
import SectionConjecture.LogBound.RationalJets.Equations

/-!
# Extending a solution to all orders

Lemma 12.2 (`lem:equations`). The fixed rational expressions need only be defined at the chosen centre.
-/

namespace SectionConjecture.LogBound.RationalJets

noncomputable section

open MvPolynomial Module
open Equations.Jet Equations.Jet.Ambient Division.Evaluation

variable {σ τ κ ρ : Type} {i R : ℕ}
variable {x : σ → ℂ} {y : τ → ℂ} {f : κ → MvPolynomial σ ℂ}
  {P : Data ℂ σ τ}

/-- A tuple of coordinates in the second presentation induces
a homomorphism once its values solve the old equations. -/
theorem pull (i : ℕ) {δ : Type} {c : δ → ℂ} {g : ρ → MvPolynomial δ ℂ}
    (hg : ∀ a, aeval c (g a) = 0) (u : σ → δ) (hu : c ∘ u = x)
    (h : ∀ j, aeval (input i c g ∘ u) (f j) = 0) :
    ∃ e : Ring i x f →ₐ[ℂ] Ring i c g, ∀ j, e (input i x f j) = input i c g (u j) := by
  have hz : residue i hg ∘ (input i c g ∘ u) = x := by
    rw [← Function.comp_assoc, residue_input, hu]
  exact ⟨substitution i x hg _ hz f h, fun j => subst_input i x hg _ hz f h j⟩

namespace Data

/-- Nonzero denominators at the centre are already units after
imposing any equations and truncating to any positive order. -/
theorem Defined.input (h : P.Defined x) (i : ℕ) (f : κ → MvPolynomial σ ℂ) :
    P.Defined (Division.Evaluation.input i x f) :=
  fun j => Division.Evaluation.unit i x f (P.den j) (h j)

variable (i : ℕ) (hf : ∀ j, aeval x (f j) = 0)
  (hx : P.Defined x) (hy : P.Solves x y)

include hf hy

/-- The solution in the original jet ring reduces to the
prescribed coordinates at the centre. -/
theorem reduce_values :
    residue i hf ∘ (hx.input i f).values = y := by
  have h := (hx.input i f).solves.map (residue i hf)
  rw [residue_input] at h
  exact hx.unique h hy

include hx in
/-- The map from the extended jet ring that computes every
additional variable in the original ring. -/
theorem eliminate :
    ∃ e : Ring i (Sum.elim x y) (P.graph f) →ₐ[ℂ] Ring i x f,
      ∀ j, e (input i (Sum.elim x y) (P.graph f) (Sum.inl j)) = input i x f j := by
  let z := Sum.elim (input i x f) (hx.input i f).values
  have hz : residue i hf ∘ z = Sum.elim x y := by
    funext j
    cases j with
    | inl j => exact congrFun (residue_input i hf) j
    | inr j => exact congrFun (reduce_values i hf hx hy) j
  have h := (hx.input i f).solves.extend (holds (c := x) (g := f) i)
  exact ⟨substitution i _ hf z hz _ h, fun j => subst_input i _ hf z hz _ h (Sum.inl j)⟩

/-- The map in the other direction keeps the old coordinates
as the first block of the extended polynomial presentation. -/
theorem embed :
    ∃ e : Ring i x f →ₐ[ℂ] Ring i (Sum.elim x y) (P.graph f),
      ∀ j, e (input i x f j) = input i (Sum.elim x y) (P.graph f) (Sum.inl j) := by
  refine pull (f := f) i (hy.extend hf) Sum.inl rfl ?_
  exact ((holds_iff (P := P) (f := f) _).mp (holds i)).1

end Data

end
end SectionConjecture.LogBound.RationalJets
