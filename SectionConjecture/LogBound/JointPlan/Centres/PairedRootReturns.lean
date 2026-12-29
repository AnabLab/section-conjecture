import SectionConjecture.LogBound.JointPlan.Centres.LiftPairing
import OAI.AlgebraicGeometry.ZilberPink.Availability.EmbeddingReturn
import OAI.NumberTheory.Transcendence.Fields.CountableImages
import Mathlib.FieldTheory.IsAlgClosed.Classification

/-!
# One return embedding on both algebraic fibres

When both arithmetic places are given, choose the conjugation on the
entire algebraic field. Every member of the original pairing then gives
a return with that same embedding. No new pairing is selected.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.LiftPairing

open OAI.AlgebraicGeometry.ZilberPink.Availability
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems

variable {k : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]

/-- Use the same embedding at every lift, on either side and on
every finite cover defined over the ordinary algebraic field. -/
theorem paired_root_returns (σ τ : k →+* ℂ) :
    ∃ e : ℂ ≃+* ℂ, e.toRingHom.comp σ = τ ∧
      ∀ {H : Hall} {I : Type} (β : I → H.A →+* k) (x y : I → H.Mark),
        (∀ i, H.eval (x i) = σ.comp (β i)) →
        (∀ i, H.eval (y i) = τ.comp (β i)) →
        ∃ p : I → EmbeddingReturn H,
          ∀ i, (p i).x = x i ∧ (p i).y = y i ∧ (p i).φ = e.toRingHom := by
  have : Countable k := Set.countable_univ_iff.mp
    ((Algebraic.countable ℚ k).mono fun x _ => Algebra.IsAlgebraic.isAlgebraic x)
  obtain ⟨e, he⟩ := Fields.conjugate_of_countable σ τ (Set.countable_range _)
    (fun x => (map_eq_zero_iff _ σ.injective).trans (map_eq_zero_iff _ τ.injective).symm)
  have via : e.toRingHom.comp σ = τ := RingHom.ext he
  refine ⟨e, via, ?_⟩
  intro H I β x y hx hy
  have eq (i) : e.toRingHom.comp (H.eval (x i)) = H.eval (y i) := by
    rw [hx, hy, ← RingHom.comp_assoc, via]
  exact ⟨fun i => ⟨x i, y i, e.toRingHom, eq i⟩, fun _ => ⟨rfl, rfl, rfl⟩⟩

variable [IsAlgClosed k] {S E : Type} [CommRing S] [CommRing E] [Algebra S E]
    [Module.Free S E] [Module.Finite S E] [Algebra.Etale S E]

/-- At the two algebraic centres the same conjugation works for all
the given Hall markings above the chosen lifts. -/
theorem paired_root_marks (σ τ : k →+* ℂ) :
    ∃ e : ℂ ≃+* ℂ, e.toRingHom.comp σ = τ ∧
      ∀ (P : LiftPairing (S := S) E k) (i : ℕ) {H : Hall} (d : H.A →+* E)
        (x y : P.Γ i → Bool → H.Mark),
        (∀ j, H.eval (x j false) = (P.commonAt i σ j).toRingHom.comp d) →
        (∀ j, H.eval (x j true) = (P.arcAt i σ j).toRingHom.comp d) →
        (∀ j, H.eval (y j false) = (P.commonAt i τ j).toRingHom.comp d) →
        (∀ j, H.eval (y j true) = (P.arcAt i τ j).toRingHom.comp d) →
        ∃ p : P.Γ i → Bool → EmbeddingReturn H,
          ∀ j a, (p j a).x = x j a ∧ (p j a).y = y j a ∧ (p j a).φ = e.toRingHom := by
  obtain ⟨e, he, all⟩ := paired_root_returns σ τ
  refine ⟨e, he, ?_⟩
  intro P i H d x y xc xa yc ya
  let β : (P.Γ i × Bool) → H.A →+* k :=
    fun ja => (if ja.2 then (P.pair i ja.1).toRingHom else ja.1.toRingHom).comp d
  have sx (j : P.Γ i × Bool) : H.eval (x j.1 j.2) = σ.comp (β j) := by
    rcases j with ⟨j, a⟩
    cases a
    · exact xc j
    · exact xa j
  have sy (j : P.Γ i × Bool) : H.eval (y j.1 j.2) = τ.comp (β j) := by
    rcases j with ⟨j, a⟩
    cases a
    · exact yc j
    · exact ya j
  obtain ⟨p, hp⟩ := all (H := H) β (fun j => x j.1 j.2) (fun j => y j.1 j.2) sx sy
  exact ⟨fun j a => p (j, a), fun j a => hp (j, a)⟩

end SectionConjecture.LogBound.JointPlan.Centres.LiftPairing
