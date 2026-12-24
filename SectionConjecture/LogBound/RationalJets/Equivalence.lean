import SectionConjecture.LogBound.RationalJets.Lift

/-!
# Jet algebras of a rational graph

Lemma 12.2 (`lem:equations`). The new coordinates are determined
by the old ones in the entire jet, including its nilpotents.
-/

namespace SectionConjecture.LogBound.RationalJets

noncomputable section

open MvPolynomial Module
open Equations.Jet Equations.Jet.Ambient Division.Evaluation

variable {σ τ κ ρ : Type} {i R : ℕ}
variable {x : σ → ℂ} {y : τ → ℂ} {f : κ → MvPolynomial σ ℂ}
  {P : Data ℂ σ τ}

namespace Data

/-- Invertible denominators remain invertible under any change
of algebra. -/
theorem Defined.map {k A B : Type} [Field k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] {Q : Data k σ τ} {z : σ → A}
    (h : Q.Defined z) (φ : A →ₐ[k] B) : Q.Defined (φ ∘ z) := by
  intro j
  have h' := (h j).map φ
  rw [comp_aeval_apply] at h'
  exact h'

/-- A self-map that fixes the old coordinates fixes the entire
graph wherever the denominators are units. -/
theorem rigid {A : Type} [CommRing A] [Algebra ℂ A] {z : σ ⊕ τ → A}
    (hy : P.Solves (z ∘ Sum.inl) (z ∘ Sum.inr))
    (hz : P.Defined (z ∘ Sum.inl)) (φ : A →ₐ[ℂ] A)
    (h : ∀ j, φ (z (.inl j)) = z (.inl j)) : ∀ j, φ (z j) = z j := by
  have hh := hy.map φ
  rw [show φ ∘ (z ∘ Sum.inl) = z ∘ Sum.inl from funext h] at hh
  rintro (j | j)
  · exact h j
  · exact congrFun (hz.unique hh hy) j

/-- Adjoining a regular tuple preserves the jet algebra at each
order, by an isomorphism that keeps all original coordinates. -/
theorem graph_iso (i : ℕ) (hf : ∀ j, aeval x (f j) = 0) (hx : P.Defined x)
    (hy : P.Solves x y) :
    ∃ e : Ring i x f ≃ₐ[ℂ] Ring i (Sum.elim x y) (P.graph f),
      ∀ j, e (input i x f j) = input i (Sum.elim x y) (P.graph f) (Sum.inl j) := by
  obtain ⟨u, hu⟩ := embed i hf hy
  obtain ⟨v, hv⟩ := eliminate i hf hx hy
  let z := input i (Sum.elim x y) (P.graph f)
  have hdef : P.Defined (z ∘ Sum.inl) := by
    rw [← show u ∘ input i x f = z ∘ Sum.inl from funext hu]
    exact (hx.input i f).map u
  have hsolve := ((holds_iff (P := P) (f := f) z).mp (holds i)).2
  have h₁ : u.comp v = AlgHom.id ℂ _ := by
    apply RationalJets.ext
    apply rigid hsolve hdef
    intro j
    rw [AlgHom.comp_apply, hv, hu]
  have h₂ : v.comp u = AlgHom.id ℂ _ := by
    apply RationalJets.ext
    intro j
    rw [AlgHom.comp_apply, hu, hv]
    rfl
  exact ⟨AlgEquiv.ofAlgHom u v h₁ h₂, hu⟩

end Data

end
end SectionConjecture.LogBound.RationalJets
