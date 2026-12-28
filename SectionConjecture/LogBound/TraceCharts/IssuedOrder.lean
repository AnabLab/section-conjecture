import OAI.NumberTheory.Transcendence.Deep.Lisse.Affine
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Equiv.Basic

/-!
# Reindex the issued fibres for a receiver

Trmark 119–160, trchoice 348–425 and Proof-InternalSpecialization §1.
The geometric index is fixed at issue. A receiver pairs the actual
lifts separately. Transport across the inverse identities of that
pairing keeps every individual sheet evaluation and the window.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence

variable {E k : Type} [CommRing E] [Field k]

section

variable {Γ Ω Λ : Type} {V : Λ → Type} (s : ∀ l, V l → Type)
    [∀ l v, CommRing (s l v)] [∀ l v, Algebra E (s l v)]
    (base : Γ ≃ Ω) (x : Ω → E →+* k) (p : Ω → Ω) (hp : ∀ o, p o = o)
    {m w : ℕ}
    (ord : Fin m ≃ (Σ i : Γ, ∀ l j, Sol (x (base i)) (s l j)) × Fin w)

/-- Use each seed’s own vertex set in the issued enumeration. The map `p`
is either composition of the receiver pairing with its inverse. -/
def reindexSeeds : Fin m ≃ (Σ o : Ω, ∀ l j, Sol (x (p o)) (s l j)) × Fin w :=
  ord.trans <| Equiv.prodCongr
    (Equiv.sigmaCongr (β₁ := fun i => ∀ l j, Sol (x (base i)) (s l j))
      (β₂ := fun o => ∀ l j, Sol (x (p o)) (s l j)) base fun i =>
      Equiv.piCongrRight fun l => Equiv.piCongrRight fun j =>
        EtSite.solCast (A := s l j) (congrArg x (hp (base i)).symm)) (Equiv.refl _)

theorem reindexSeeds_lift (a : Fin m) :
    (reindexSeeds s base x p hp ord a).1.1 = base (ord a).1.1 := rfl

theorem reindexSeeds_read (a : Fin m) (l : Λ) (j : V l) :
    ((reindexSeeds s base x p hp ord a).1.2 l j).toRingHom = ((ord a).1.2 l j).toRingHom := rfl

theorem reindexSeeds_window (a : Fin m) :
    (reindexSeeds s base x p hp ord a).2 = (ord a).2 := rfl

end

variable {Γ Ω Λ V : Type} (s : Λ → V → Type)
    [∀ l v, CommRing (s l v)] [∀ l v, Algebra E (s l v)]
    (base : Γ ≃ Ω) (x : Ω → E →+* k) (p : Ω → Ω) (hp : ∀ o, p o = o)
    {m w : ℕ}
    (ord : Fin m ≃ (Σ i : Γ, ∀ l j, Sol (x (base i)) (s l j)) × Fin w)

/-- Read the lift through the enumeration supplied at issue. The map `p`
is either composition of the receiver pairing with its inverse. -/
def reindexIssued : Fin m ≃ (Σ o : Ω, ∀ l j, Sol (x (p o)) (s l j)) × Fin w :=
  reindexSeeds (V := fun _ => V) s base x p hp ord

theorem reindexIssued_lift (a : Fin m) :
    (reindexIssued s base x p hp ord a).1.1 = base (ord a).1.1 := rfl

theorem reindexIssued_read (a : Fin m) (l : Λ) (j : V) :
    ((reindexIssued s base x p hp ord a).1.2 l j).toRingHom = ((ord a).1.2 l j).toRingHom := rfl

theorem reindexIssued_window (a : Fin m) :
    (reindexIssued s base x p hp ord a).2 = (ord a).2 := rfl

end SectionConjecture.LogBound.TraceCharts
