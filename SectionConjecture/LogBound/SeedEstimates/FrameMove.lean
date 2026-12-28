import SectionConjecture.LogBound.SeedEstimates.GeometricCoordinates
import SectionConjecture.LogBound.ScalarCopy.Internal

/-!
# From the column coordinates to the stage coordinates

For M3 the ordinary flag at a vertex has a fixed ordering. Identifying the
same internal flag in two coordinate systems transports the externalized
flag by the prescribed permutation of those coordinates.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence Groups Matrix MatrixApprox PeriodBounds MarkedSystems FormalFlags
open Nonstandard FlagInterpolation
open ScalarCopy.Labels (columns)

private theorem same_entry (n : FI) (j : n.α) :
    ∀ᵂ M, ∀ {I : Type} [FrameIx I] (i : n.α ≃ (columns n).E) (e : n.α ≃ I),
      Coordinates n i → Coordinates n e →
      ∀ (x : iVec ℂ I) (y : iVec ℂ (columns n).E),
        ☆((⟨⬡(ixOf I), x⟩ : Σ k : FI, k.α → ℂ) = ⟨⬡(columns n), y⟩) →
          asVec ℂ I x (e j) = asVec ℂ (columns n).E y (i j) := by
  eventually M =>
  intro I _ i e hi he x y h
  rw [asVec_apply, asVec_apply]
  transfer +merge [h, he.2 j, hi.2 j]
  rename_i h₁ h₂
  cases h
  cases h₁
  cases h₂
  rfl

/-- If the stage and the column table carry one internal flag, their two
externalizations agree under the change of ordered coordinates. -/
theorem Coordinates.move_flag (n : FI) :
    ∀ᵂ M, ∀ [IndexWorld M] {I : Type} [FrameIx I] [Fintype I] [Fintype (columns n).E]
      (i : n.α ≃ (columns n).E) (e : n.α ≃ I),
      Coordinates n i → Coordinates n e →
      ∀ (F : iFlt ℂ (columns n).E) (G : iFlt ℂ I),
        ☆((⟨⬡(ixOf I), G⟩ : Σ k : FI, ModuleFlag ℂ k) = ⟨⬡(columns n), F⟩) →
          asFlt ℂ I G = push (basisMap (★ℂ) (i.symm.trans e)) (asFlt ℂ (columns n).E F) := by
  have all := Filter.eventually_all.mpr (same_entry n)
  eventually M =>
  intro _ I _ _ _ i e hi he F G h
  ext k v
  obtain ⟨x, rfl⟩ := ‡(asVec_surjective ℂ) I v
  obtain ⟨y, hy⟩ : ∃ y : iVec ℂ (columns n).E,
      ☆((⟨⬡(ixOf I), x⟩ : Σ k : FI, k.α → ℂ) = ⟨⬡(columns n), y⟩) := by
    transfer +merge [he.1]
    rename_i he'
    cases he'
    exact ⟨_, rfl⟩
  have hxy : (basisMap (★ℂ) (i.symm.trans e)) *ᵥ asVec ℂ (columns n).E y = asVec ℂ I x := by
    rw [basisMap_mulVec_equiv]
    funext a
    obtain ⟨j, rfl⟩ := e.surjective a
    change asVec ℂ (columns n).E y (i (e.symm (e j))) = _
    rw [e.symm_apply_apply]
    exact (‡all j i e hi he x y hy).symm
  have hm : asVec ℂ I x ∈ asFlt ℂ I G k ↔ asVec ℂ (columns n).E y ∈ asFlt ℂ (columns n).E F k := by
    rw [asFlt_apply, asFlt_apply, ‡(asSub_mem ℂ) I _ _, ‡(asSub_mem ℂ) (columns n).E _ _]
    unfold fltLevel
    transfer +merge [h, hy]
    cases h
    cases hy
    rfl
  change _ ↔ _ ∈ ModuleFlag.map (basisMap (★ℂ) (i.symm.trans e)) (asFlt ℂ (columns n).E F) k
  rw [hm, ModuleFlag.mem_map, ← hxy]
  exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨_, hv, eq⟩ => (mbij_basisMap (i.symm.trans e)).injective eq ▸ hv⟩

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
