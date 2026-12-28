import SectionConjecture.LogBound.SeedEstimates.GeometricArrows

/-!
# The ordinary Betti arrow at a displaced grading

For #2721, trcal 113–131. Use the ordinary graded homomorphism at the
displaced mark with the same ordered Betti indices as at the reference.
The arrow on the Laurent flags continues to be taken at the reference.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid Transport OrdinaryTree MatrixApprox

variable {R P : Type} [CommRing R] {i j : FI} {φ : P → R →+* ℂ}
  {B : P → PointComparison i} {C : P → PointComparison j}

/-- The same matrix in the two assigned frames intertwines the gradings at
any common displaced mark. The coordinate identifications are fixed. -/
theorem Arrow.centre_square (a : Arrow R i j) (agree : a.agrees φ B C) :
    ∀ᵂ M, ∀ [IndexWorld M] {I J : Type} [Fintype I] [DecidableEq I] [FrameIx I]
      [Fintype J] [DecidableEq J] [FrameIx J] (e : i.α ≃ I) (q : j.α ≃ J),
      Coordinates i e → Coordinates j q →
      ∀ (y : ★P) (b : internalDiagram I) (c : internalDiagram J),
      ☆((⟨⬡(ixOf I), ⬡b⟩ : Σ k : FI, PointComparison k) = ⟨i, B ⬡y⟩) →
      ☆((⟨⬡(ixOf J), ⬡c⟩ : Σ k : FI, PointComparison k) = ⟨j, C ⬡y⟩) →
      let g := (a.betti.submatrix q.symm e.symm).map (Rat.castHom (★ℂ))
      g * (asGL ℂ I ✧((⬡b).H)).val = (asGL ℂ J ✧((⬡c).H)).val * g := by
  eventually M =>
  intro _ I J _ _ _ _ _ _ e q he hq y b c hb hc g
  obtain ⟨β, hβ, std⟩ := ‡(a.betti_matrix) e q he hq
  have eq : g = (asMat ℚ J I β).map (algebraMap (★ℚ) (★ℂ)) := by
    rw [std]
    exact Matrix.ext fun _ _ => (map_ratCast (algebraMap (★ℚ) (★ℂ)) _).symm
  have h : ☆((⬡b).M.IsHom (⬡c).M (β.map (algebraMap ℚ ℂ))) := by
    transfer +merge [hβ, hb, hc]
    cases hβ
    cases hb
    cases hc
    exact (agree _).M
  rw [eq]
  lin_transfer [h]
  exact fun hh => PointComparison.H_sq _ _ hh

/-- At every pick the actual Betti matrix recorded by the evaluation
carries the two displaced gradings. The witness for the reference matrix
is used in its original order, including for an inverse image. -/
theorem Arrow.stage_centre_square (a : Arrow R i j) (agree : a.agrees φ B C) :
    ∀ᵂ M, ∀ [IndexWorld M] [BandRules M] [AutWorld M] {S : Transport.Scale}
      {u : Stage R P S} (v : StageArrow S)
      [Fintype v.I] [DecidableEq v.I] [Fintype v.J] [DecidableEq v.J],
      u.sameArrow ⟨i, j, a⟩ v → ∀ (y : ★P) (b : internalDiagram v.I) (c : internalDiagram v.J),
      ☆((⟨⬡(ixOf v.I), ⬡b⟩ : Σ k : FI, PointComparison k) = ⟨i, B ⬡y⟩) →
      ☆((⟨⬡(ixOf v.J), ⬡c⟩ : Σ k : FI, PointComparison k) = ⟨j, C ⬡y⟩) →
      ∀ p, let g := (v.betti p).map (Rat.castHom (★ℂ))
        g * (asGL ℂ v.I ✧((⬡b).H)).val = (asGL ℂ v.J ✧((⬡c).H)).val * g := by
  eventually M =>
  intro _ _ _ S u v _ _ _ _ h y b c hb hc p
  obtain ⟨e, q, he, hq, _, rat⟩ := h
  have eq : v.betti p = a.betti.submatrix q.symm e.symm := by
    have hp : (v.betti p).submatrix q e = a.betti := rat p
    rw [← hp]
    ext r t
    simp
  dsimp only
  rw [eq]
  exact ‡(a.centre_square agree) e q he hq y b c hb hc

end
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
