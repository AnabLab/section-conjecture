import SectionConjecture.LogBound.SeedEstimates.GeometricCoordinates

/-!
# The evaluated arrow in the specified vertex coordinates

At each fixed ordinary index the marked coordinate has a unique value.
Consequently the indices used for the filtered splitting also read the
rational matrix of the corresponding evaluated arrow.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability
open OAI.NumberTheory.Transcendence Groups Matrix
open Nonstandard Grid Transport

/-- The order of an ordinary vertex is uniquely determined in every matching frame. -/
theorem Coordinates.unique (n : FI) :
    ∀ᵂ M, ∀ {I : Type} [FrameIx I] {e q : n.α ≃ I},
      Coordinates n e → Coordinates n q → e = q := by
  have one (i : n.α) : ∀ᵂ M, ∀ (k : Ix) (x y : k.E),
      ☆((⟨k, x⟩ : Σ l : FI, l.α) = ⟨n, i⟩) →
      ☆((⟨k, y⟩ : Σ l : FI, l.α) = ⟨n, i⟩) → x = y := by
    eventually M =>
    intro k x y hx hy
    transfer +merge [hx, hy]
    exact eq_of_heq (Sigma.mk.inj (hx.trans hy.symm)).2
  have all := Filter.eventually_all.mpr one
  eventually M =>
  intro I _ e q he hq
  exact Equiv.ext fun i => (toIx I).injective (‡all i _ _ _ (he.2 i) (hq.2 i))

/-- At every pick the actual Betti map has the prescribed entries in the
given pair of coordinate orders, even if the matching witness chose them separately. -/
theorem Stage.sameArrow.betti_eq {R P : Type} [CommRing R] {i j : FI} (f : Arrow R i j) :
    ∀ᵂ M, ∀ [BandRules M] [AutWorld M] {S : Transport.Scale} {u : Stage R P S}
      {b : StageArrow S} {e : i.α ≃ b.I} {q : j.α ≃ b.J},
      u.sameArrow ⟨i, j, f⟩ b → Coordinates i e → Coordinates j q →
      ∀ p, b.betti p = f.betti.submatrix q.symm e.symm := by
  eventually M =>
  intro _ _ S u b e q h he hq p
  obtain ⟨e', q', he', hq', _, hβ⟩ := h
  obtain rfl := ‡(Coordinates.unique i) he he'
  obtain rfl := ‡(Coordinates.unique j) hq hq'
  have eq : (b.betti p).submatrix q e = f.betti := hβ p
  rw [← eq]
  ext a c
  simp

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
