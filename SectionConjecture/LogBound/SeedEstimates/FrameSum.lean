import SectionConjecture.LogBound.SeedEstimates.MeasuredFrames
import SectionConjecture.LogBound.SeedEstimates.GeometricCoordinates

/-!
# Ordered frame changes at a sum

Trmark 298–318. The two child orders determine the order on a sum.
This applies to the rational bases in the instruction and to the
integral actions read at the expansion return.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds
open Nonstandard Grid MatrixApprox
open scoped Grid

theorem inOrder_sum {i j : FI} {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (e : i.α ≃ I) (q : j.α ≃ J)
    (g : GL i.α ℚ) (h : GL j.α ℚ) :
    inOrder (i := FI.of (i.α ⊕ j.α)) (e.sumCongr q) (glSum (g,h)) =
      glSum (inOrder e g, inOrder q h) := by
  apply Units.ext
  ext x y
  cases x <;> cases y <;> rfl

theorem Coordinates.sum_turn (i j : FI) :
    ∀ᵂ M, ∀ [IndexWorld M] [BandRules M] {I J : Type} [FrameIx I] [FrameIx J]
      [DecidableEq I] [DecidableEq J] [Fintype I] [Fintype J]
      (x : iGL ℤ_[2] I) (y : iGL ℤ_[2] J)
      (p : ★(GL i.α ℤ_[2])) (t : ★(GL j.α ℤ_[2])),
      ☆((⟨⬡(ixOf I), x⟩ : Σ n : FI, GL n.α ℤ_[2]) = ⟨i,p⟩) →
      ☆((⟨⬡(ixOf J), y⟩ : Σ n : FI, GL n.α ℤ_[2]) = ⟨j,t⟩) →
      ∃ z : iGL ℤ_[2] (I ⊕ J),
        ☆((⟨⬡(ixOf (I ⊕ J)), z⟩ : Σ n : FI, GL n.α ℤ_[2]) =
          ⟨FI.of (i.α ⊕ j.α), glSum (p,t)⟩) ∧
        asGL ℤ_[2] (I ⊕ J) z = glSum (asGL ℤ_[2] I x, asGL ℤ_[2] J y) := by
  eventually M =>
  intro _ _ I J _ _ _ _ _ _ x y p t hx hy
  refine ⟨✧(glSum (x,y)), ?_, (‡(asGL_glSum ℤ_[2]) I J x y).symm⟩
  transfer +merge [hx,hy]
  cases hx
  cases hy
  rfl

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
