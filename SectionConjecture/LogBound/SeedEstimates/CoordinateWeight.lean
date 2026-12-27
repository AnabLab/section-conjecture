import SectionConjecture.LogBound.SeedEstimates.FrameMove
import SectionConjecture.LogBound.SeedEstimates.FrameTable
import SectionConjecture.LogBound.SeedEstimates.FinRat
import SectionConjecture.LogBound.SeedCategory.MatchedTable

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability Nonstandard
open OAI.NumberTheory.Transcendence Groups Matrix MatrixApprox PeriodBounds MarkedSystems FormalFlags

/-- The fixed rational weight in the specified Betti coordinates. -/
theorem Coordinates.rational_flag (n : FI) (W : ModuleFlag ℚ n) (hw : W.Good) :
    ∀ᵂ M, ∀ [IndexWorld M] [BaseArith M] {I : Type} [FrameIx I] [Fintype I]
      (e : n.α ≃ I), Coordinates n e → ∀ G : iFlt ℂ I,
        ☆((⟨⬡(ixOf I), G⟩ : Σ k : FI, ModuleFlag ℂ k) =
          ⟨n, W.vecScale (Rat.castHom ℂ)⟩) →
          asFlt ℂ I G = (W.map (basisMap ℚ e)).vecScale (Rat.castHom (★ℂ)) := by
  classical
  let a : Fin (Fintype.card n.α) ≃ n.α := (Fintype.equivFin n.α).symm
  obtain ⟨U, d, hU⟩ := (hw.map (mbij_basisMap (R := ℚ) a.symm).2).exists_framed
  have hW : W = FlagInterpolation.push (basisMap ℚ a)
      (FlagInterpolation.push U.val (FlagInterpolation.std d)) := by
    calc W = W.map (basisMap ℚ a * basisMap ℚ a.symm) := by
          rw [basisMap_mul_symm, ModuleFlag.map_one_mat]
      _ = (W.map (basisMap ℚ a.symm)).map (basisMap ℚ a) := ModuleFlag.map_mul_mat _ _ _
      _ = _ := by rw [hU]; rfl
  have scale {L : Type} [Field L] (σ : ℚ →+* L) :
      W.vecScale σ = FlagInterpolation.push (basisMap L a)
        (FlagInterpolation.push (U.val.map σ) (FlagInterpolation.std d)) := by
    rw [hW]
    change ((framed U.val d).map (basisMap ℚ a)).vecScale σ = _
    rw [ModuleFlag.scale_map, ModuleFlag.scale_frame, basisMap_map]
    rfl
  eventually M =>
  intro _ _ I _ _ e he G hG
  have : Finite (ScalarCopy.Labels.columns n).E := ‡(Ix.finite_fixed n)
  have : Fintype (ScalarCopy.Labels.columns n).E := Fintype.ofFinite _
  obtain ⟨i, hi⟩ := ‡(Coordinates.fixed n)
  have hl := ‡(Coordinates.labels n) i hi
  have hF : asFlt ℂ (ScalarCopy.Labels.columns n).E ✧(W.vecScale (Rat.castHom ℂ)) =
      FlagInterpolation.push (basisMap (★ℂ) (a.trans i))
        (FlagInterpolation.push (U.val.map (Rat.castHom (★ℂ))) (FlagInterpolation.std d)) := by
    rw [← ‡(fin_rat_star U.val) ☆(U.val.map (algebraMap ℚ ℂ)) (by transfer; rfl)]
    refine Eq.trans ?_ (‡(fin_table_star (Z := n) a d) i hl ☆(U.val.map (algebraMap ℚ ℂ)))
    congr 1
    lin_transfer
    rw [scale, RingHom.ext_rat (Rat.castHom ℂ) (algebraMap ℚ ℂ)]
  have hm := ‡(Coordinates.move_flag n) i e hi he
    (✧(W.vecScale (Rat.castHom ℂ)) : iFlt ℂ (ScalarCopy.Labels.columns n).E) G
  refine (hm ?_).trans ?_
  · lin_transfer [hG]
    exact id
  · rw [hF, ModuleFlag.scale_map, scale, basisMap_map]
    change FlagInterpolation.push _ (FlagInterpolation.push _ _) =
      FlagInterpolation.push (basisMap (★ℂ) e) (FlagInterpolation.push (basisMap (★ℂ) a) _)
    rw [← FlagInterpolation.push_mul, ← FlagInterpolation.push_mul (basisMap (★ℂ) e),
      ← basisMap_comp, ← basisMap_comp]
    congr 2
    funext k
    simp

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
