import SectionConjecture.PartI.JetGluing
import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-! # The projection from first jets to the geometric special fibre -/

noncomputable section

namespace SectionConjecture.LocalCover

open AlgebraicGeometry CategoryTheory Limits
open scoped MonObj

variable (p : ℕ) [Fact p.Prime]

local notation "F̄" => AlgebraicClosure (ZMod p)

variable {p} {O : Type} [CommRing O]

variable (p) in
/-- The special fibre `𝒵 ⊗_O F̄_p` of `𝒵`, along `O → W(F̄_p) → F̄_p` (`θ`, then the first Witt
coordinate). Its `R`-points are the `R`-points of `𝒵`, where `R` is an `O`-algebra through
`O → F̄_p → R`, that is through `wittBase` and `W₂(R) → R`. -/
def jetSpecialFibre (θ : O →+* WittVector p F̄) (𝒵 : Over (Spec (.of O))) : Over (Spec (.of F̄)) :=
  Over.mk (Limits.pullback.snd 𝒵.hom
    (Spec.map (CommRingCat.ofHom (WittVector.constantCoeff.comp θ))))

instance {θ : O →+* WittVector p F̄} {𝒵 : Over (Spec (.of O))} [IsProper 𝒵.hom] :
    IsProper (jetSpecialFibre p θ 𝒵).hom := by
  dsimp [jetSpecialFibre]; infer_instance

section SpecialReduction

variable {θ : O →+* WittVector p (AlgebraicClosure (ZMod p))} {𝒵 : Over (Spec (.of O))}

/-- Reduction along the zeroth Witt coordinate lies over the residue map induced by `θ`. -/
theorem JetScheme.reduction_comp_hom (J : JetScheme p θ 𝒵) :
    J.reduction ≫ 𝒵.hom =
      J.sch.hom ≫ Spec.map (CommRingCat.ofHom (WittVector.constantCoeff.comp θ)) := by
  apply AffinePoints.left_ext
  intro R _ _ x
  rw [← Category.assoc, J.reduction_apply, Category.assoc, Over.w,
    ← Category.assoc, Over.w]
  change Spec.map (CommRingCat.ofHom (wittZero p R)) ≫
    Spec.map (CommRingCat.ofHom (wittBase p θ R)) =
    Spec.map (CommRingCat.ofHom (algebraMap F̄ R)) ≫ _
  have h : (wittZero p R).comp (wittBase p θ R) =
      (algebraMap F̄ R).comp (WittVector.constantCoeff.comp θ) := by
    ext a
    simp [wittBase, WittVector.coeff_truncate, WittVector.map_coeff]
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, h]

/-- Projection from first jets to the geometric special fibre (draft §2 l.259–264). -/
def JetScheme.specialReduction (J : JetScheme p θ 𝒵) :
    J.sch ⟶ jetSpecialFibre p θ 𝒵 :=
  Over.homMk (pullback.lift J.reduction J.sch.hom J.reduction_comp_hom)
    (pullback.lift_snd _ _ _)

/-- The projection to the special fibre factors reduction to the model. -/
theorem JetScheme.specialReduction_fst (J : JetScheme p θ 𝒵) :
    J.specialReduction.left ≫
      pullback.fst 𝒵.hom (Spec.map (CommRingCat.ofHom (WittVector.constantCoeff.comp θ))) =
        J.reduction :=
  pullback.lift_fst _ _ _

end SpecialReduction
end SectionConjecture.LocalCover
