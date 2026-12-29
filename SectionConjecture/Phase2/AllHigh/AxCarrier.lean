import SectionConjecture.Phase2.AllHigh.Directions
import SectionConjecture.AbelianVarieties.Subvariety.Relative

/-! # Lifting a closed subset to the abelian variety of its geodesic closure -/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory SAV
open scoped MonObj

namespace SectionConjecture.Phase2.AllHigh

open AV HighProjection

/-- An irreducible closed subset through the origin lifts to an irreducible closed
subset of the abelian variety of its geodesic closure, preserving the origin and dimension.
This is the passage to the abelian direction in §3, `lem:ax-product`, of *The Abelian
Zilber–Pink Conjecture* (24 September 2026). -/
theorem exists_lift_to_geodesicClosure {P : AbVar ℂ} {W : Set P.sch.left}
    (hW : IsClosed W) (hWi : IsIrreducible W) (h0 : image (0 : P.Point ℂ) ∈ W) :
    ∃ (B : AV.Subvariety P) (V : Set B.variety.sch.left),
      Standard.IsGeodesicClosure W 0 B ∧ IsClosed V ∧ IsIrreducible V ∧
        image (0 : B.variety.Point ℂ) ∈ V ∧ Set.MapsTo B.varietyInclusion.left V W ∧
        dimN V = dimN W := by
  obtain ⟨B, hB⟩ := exists_isGeodesicClosure hWi h0
  have hshift : shift (0 : P.Point ℂ) = 𝟙 P.sch := by
    change (𝟙 P.sch) / (base P ≫ 1) = _
    rw [MonObj.comp_one, div_one]
  have hsub : W ⊆ B.carrier := by
    have hs := hB.subset
    rw [hshift, Over.id_left] at hs
    exact hs
  have hVi := B.isIrreducible_preimage hsub hWi
  refine ⟨B, B.incl ⁻¹' W, hB, hW.preimage B.isClosedEmbedding_incl.continuous,
    hVi, ?_, fun _ hx => hx, ?_⟩
  · change B.incl (image (0 : B.variety.Point ℂ)) ∈ W
    rw [← B.image_embed, map_zero]
    exact h0
  · exact_mod_cast (dimN_eq hVi).trans
      ((B.topologicalKrullDim_preimage hsub).trans (dimN_eq hWi).symm)

end SectionConjecture.Phase2.AllHigh
