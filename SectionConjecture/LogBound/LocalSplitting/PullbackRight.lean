import SectionConjecture.LogBound.Division.Fractions
import SectionConjecture.LogBound.LocalSplitting.ReceiverPullback
import SectionConjecture.LogBound.LocalSplitting.ReceiverRight

/-!
# The independent argument on a pulled-back cover

Trperiod 982–1013. The independent coordinates only have to be
étale on a principal neighbourhood through which the pair chart
factors. Compare the readings there and restrict back to the
ordinary coordinate ring.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.LocalSplitting.Receiver.Pullback

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith
open MovingGates Specialize Division
open scoped Classical

variable {k A B D : Type} [Field k] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
  [CommRing D] (m : D →+* A) (E : Type) [CommRing E] [Algebra D E]
  {I X J T : Type} [Fintype I] [Fintype X] [Fintype J] [Fintype T]
  (j : B →ₐ[k] A) (δ : I → B) (slot : X → A)
  (he : ∃ f : B, IsUnit (j f) ∧
    (MvPolynomial.aeval (R := k) ((algebraMap B (Localization.Away f)) ∘ δ)).toRingHom.Etale)
  {qa qb : Cover m E →+* qbar} {η : X ⊕ I → Option I}
  {K : Type} [NormedField K] (σ : qbar →+* K) (z : T → K)
  {d : Axes J} {E₀ E₁ : IntermediateField ℚ qbar}

include he in
/-- The point on the ordinary right argument is fixed whenever its
argument series are obtained by renaming the common variables. -/
theorem same_right_local (u : Axes.Inputs (d.right T) E₀ (X ⊕ I)) (v : Axes.Inputs d E₁ I)
    (hu : ∀ i, u.val (Sum.inr i) = rename (Function.Embedding.inr : J ↪ T ⊕ J) (v.val i)) :
    letI := coordinates (k := k) m E (Sum.elim slot (j ∘ δ))
    ∀ (l : Lift k qa (some : X ⊕ I → Option (X ⊕ I))) (l' : Lift k qb η),
      (∀ a, spec σ z (l.read u a) = up σ (l'.read v a)) →
      qa.comp ((algebraMap A (Cover m E)).comp j.toRingHom) =
        qb.comp ((algebraMap A (Cover m E)).comp j.toRingHom) := by
  let w := Sum.elim slot (j ∘ δ)
  let := coordinates (k := k) m E w
  intro l l' h
  obtain ⟨f, hf, het⟩ := he
  let ι := algebraMap A (Cover m E)
  let ψ := Fractions.lift f j hf
  let y : I → Localization.Away f := algebraMap B (Localization.Away f) ∘ δ
  let : Algebra (MvPolynomial I k) (Localization.Away f) :=
    (MvPolynomial.aeval (R := k) y).toRingHom.toAlgebra
  have : Algebra.Etale (MvPolynomial I k) (Localization.Away f) :=
    RingHom.etale_algebraMap.mp het
  have hs : qa.comp (ι.comp ψ.toRingHom) = qb.comp (ι.comp ψ.toRingHom) := by
    refine same_right σ z l l' u v (ι.comp ψ.toRingHom) ?_ ?_ hu h
    · intro x
      change ι (ψ (MvPolynomial.aeval y (MvPolynomial.C x))) =
        ι (MvPolynomial.aeval w (MvPolynomial.C x))
      rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C, ψ.commutes]
    · intro i
      change ι (ψ (MvPolynomial.aeval y (MvPolynomial.X i))) =
        ι (MvPolynomial.aeval w (MvPolynomial.X (Sum.inr i)))
      rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X]
      exact congrArg ι (Fractions.lift_apply f j hf (δ i))
  refine RingHom.ext fun b => ?_
  have hb := RingHom.congr_fun hs (algebraMap B (Localization.Away f) b)
  change qa (ι (Fractions.lift f j hf _)) = qb (ι (Fractions.lift f j hf _)) at hb
  rw [Fractions.lift_apply] at hb
  exact hb

open Radial Ground

variable {F V H : Type} [Field F] {φ : F →+* qbar} {ω : Emb qbar}
  {p : Nat.Primes} {b : ℕ} (U : Rule φ ω p b) [Fintype H] {a : ℕ} {M L : ℝ}
  (w : V → ℕ) (c : ℕ) (P : Chart φ V H a M L) (y : H → Small φ ω U.t b)

include he in
/-- For the actual arc and common arguments the right variables
match exactly under specialization, at every truncation. -/
theorem same_right_arc (hE : ∀ x, φ x ∈ E₀) (eT : T → ℕ+) (e : J → ℕ+)
    (t : T) (r : X → T) (n : ℕ) (index : X → V) (Δ : I → J) (hd : ∀ i, Δ i ∈ d.free)
    (E₁ : IntermediateField ℚ qbar) :
    letI := coordinates (k := k) m E (Sum.elim slot (j ∘ δ))
    let u := Axes.arc U w c P y E₀ eT e t r n index Δ hE hd
    let v := Axes.common E₁ e Δ hd
    ∀ (l : Lift k qa (some : X ⊕ I → Option (X ⊕ I))) (l' : Lift k qb η),
      (∀ a, spec σ z (l.read u a) = up σ (l'.read v a)) →
      qa.comp ((algebraMap A (Cover m E)).comp j.toRingHom) =
        qb.comp ((algebraMap A (Cover m E)).comp j.toRingHom) := by
  intro u v
  refine same_right_local m E j δ slot he σ z u v ?_
  exact fun i => (rename_power Function.Embedding.inr (Sum.elim eT e) (Δ i)).symm

end SectionConjecture.LogBound.LocalSplitting.Receiver.Pullback
