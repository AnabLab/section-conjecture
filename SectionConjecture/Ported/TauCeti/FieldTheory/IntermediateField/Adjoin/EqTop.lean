/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Ported from https://github.com/TauCetiProject/TauCeti, commit 60d20a3f9e61779462285003ca03dae654693043,
file `TauCeti/FieldTheory/IntermediateField/Adjoin/EqTop.lean`.
-/
import TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop

/-!
# A compositum is generated over one factor by the other

For a tower `K ⊆ E ⊆ M` and a `K`-embedding `ι : L →ₐ[K] M`, `M` is generated over `E` by the image
of `ι` exactly when it is the compositum over `K` of the images of `E` and `L`
(`AlgHom.adjoin_range_eq_top_iff_fieldRange_sup_fieldRange_eq_top`).
-/

namespace TauCeti.IntermediateField

/-- **A compositum is generated over one factor by the other.** For a tower `K ⊆ E ⊆ M` and a
`K`-embedding `ι : L →ₐ[K] M`, `M` is generated over `E` by the image of `ι` if and only if `M` is
the compositum over `K` of the images of `E` and `L`. -/
theorem _root_.AlgHom.adjoin_range_eq_top_iff_fieldRange_sup_fieldRange_eq_top {K E L M : Type*}
    [Field K] [Field E] [Field L] [Field M] [Algebra K E] [Algebra K L] [Algebra E M] [Algebra K M]
    [IsScalarTower K E M] (ι : L →ₐ[K] M) :
    IntermediateField.adjoin E (Set.range ι) = ⊤ ↔
      (IsScalarTower.toAlgHom K E M).fieldRange ⊔ ι.fieldRange = ⊤ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · -- This is the compositum step `TauCeti.IntermediateField.adjoin_sup_fieldRange_eq_top` for
    -- `t = Set.range ι`.
    rw [sup_comm, ← adjoin_sup_fieldRange_eq_top K E M h, ← AlgHom.coe_fieldRange,
      IntermediateField.adjoin_self]
  -- Over `K`, the field generated over `E` by the image of `ι` contains both images.
  refine IntermediateField.restrictScalars_eq_top_iff.1 (top_le_iff.1 (h ▸ sup_le ?_ ?_))
  · rintro _ ⟨x, rfl⟩
    exact IntermediateField.algebraMap_mem _ x
  · rintro _ ⟨x, rfl⟩
    exact IntermediateField.subset_adjoin E _ ⟨x, rfl⟩

end TauCeti.IntermediateField
