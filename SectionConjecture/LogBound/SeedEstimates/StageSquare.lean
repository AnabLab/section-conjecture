import SectionConjecture.LogBound.SeedEstimates.MeasuredFrames
import SectionConjecture.LogBound.SeedEstimates.GeometricArrows

/-!
# The issued square at the measurement

Trmark 306–318. The input and output changes come from the returns
at this measurement. The rational matrix comes from the plan and was
fixed before taking a return. This gives the change required by
`ReadsIn.onto` and `ReadsIn.into` on the actual ordered indices.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds
open Nonstandard Grid MatrixApprox

open scoped Grid

variable {R : Type} {i j : FI}

local notation "up₂" => algebraMap ℤ_[2] ℚ_[2]
local notation "rat₂" => algebraMap ℚ ℚ_[2]

theorem Arrow.stage_square (f : Arrow R i j) :
    ∀ᵂ M, ∀ [IndexWorld M] [BandRules M]
      {I J : Type} [FrameIx I] [FrameIx J] [Fintype I] [Fintype J]
      [DecidableEq I] [DecidableEq J]
      (e : i.α ≃ I) (q : j.α ≃ J), Coordinates i e → Coordinates j q →
      ∀ (r : Matrix J I ℚ), r.submatrix q e = f.betti →
      ∀ (x : iGL ℤ_[2] I) (y : iGL ℤ_[2] J)
        (p : ★(GL i.α ℤ_[2])) (t : ★(GL j.α ℤ_[2])),
        ☆((⟨⬡(ixOf I), x⟩ : Σ n : FI, GL n.α ℤ_[2]) = ⟨i,p⟩) →
        ☆((⟨⬡(ixOf J), y⟩ : Σ n : FI, GL n.α ℤ_[2]) = ⟨j,t⟩) →
        ☆(f.betti.map rat₂ * (Motion.liftTurn p).val =
          (Motion.liftTurn t).val * f.betti.map rat₂) →
        (asGL ℤ_[2] J y).val.map dyMap * r.map (Rat.castHom (★ℚ_[2])) =
          r.map (Rat.castHom (★ℚ_[2])) * (asGL ℤ_[2] I x).val.map dyMap := by
  eventually M =>
  intro _ _ I J _ _ _ _ _ _ e q he hq r hr x y p t hx hy sq
  obtain ⟨β,hβ,std⟩ := ‡f.betti_matrix e q he hq
  have eq : r = f.betti.submatrix q.symm e.symm := by
    rw [← hr]
    ext u v
    simp
  have h : r.map (Rat.castHom (★ℚ_[2])) =
      (asMat ℚ J I β).map (algebraMap (★ℚ) (★ℚ_[2])) := by
    rw [eq, std]
    exact Matrix.ext fun _ _ => (map_ratCast (algebraMap (★ℚ) (★ℚ_[2])) _).symm
  rw [h]
  unfold dyMap
  lin_transfer [hβ, hx, hy, sq]
  intro hβ hx hy sq
  cases hβ
  cases hx
  cases hy
  exact sq.symm

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
