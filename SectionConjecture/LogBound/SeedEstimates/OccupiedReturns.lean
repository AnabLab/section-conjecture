import SectionConjecture.LogBound.SeedEstimates.LandingReturn

/-!
# Naming the occupied returns at a chosen lift

The target on the universal cover is given before issuing the slots.
Only the initial mark and the embedding need to be specified separately
at an occupied slot. The other slots keep their own data.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open MarkedWires

variable {H : Hall} {A B : Type} {R : B → ℕ → Type}

/-- Prescribe the whole marked endpoint. Agreement on regular functions
is used to form the return to this point, never to identify lifts. -/
theorem occupied_returns (ρ : EmbeddingReturn H) (K : Region)
    (pick : ∀ a, R a K.len)
    (other : A → ∀ a (L : Region), R a L.len → EmbeddingReturn H)
    (x : A → B → H.Mark) (φ : A → B → ℂ →+* ℂ)
    (via : ∀ ν a, (φ ν a).comp (H.eval (x ν a)) = H.eval ρ.y) :
    ∃ w : A → ∀ a (L : Region), R a L.len → EmbeddingReturn H,
      (∀ ν a, (w ν a K (pick a)).y = ρ.y) ∧
      (∀ ν a, let p := w ν a K (pick a)
        p.x = x ν a ∧ p.φ = φ ν a ∧ atLanding p = atLanding ρ ∧
          ∀ {J : Hall} (f : Pass H J), (p.pass f).y = (ρ.pass f).y) ∧
      (∀ ν a L, L ≠ K → w ν a L = other ν a L) ∧
      ∀ ν a j, j ≠ pick a → w ν a K j = other ν a K j := by
  classical
  let issued (ν : A) (a : B) : EmbeddingReturn H := ⟨x ν a, ρ.y, φ ν a, via ν a⟩
  let w := fun ν a => Function.update (other ν a) K
      (Function.update (other ν a K) (pick a) (issued ν a))
  have at_pick (ν : A) (a : B) : w ν a K (pick a) = issued ν a := by
    simp only [w, Function.update_self]
  refine ⟨w, ?_, ?_, ?_, ?_⟩
  · intro ν a
    rw [at_pick]
  · intro ν a
    rw [at_pick]
    exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
  · intro ν a L h
    exact Function.update_of_ne h _ _
  · intro ν a j h
    simp only [w, Function.update_self, Function.update_of_ne h]

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
