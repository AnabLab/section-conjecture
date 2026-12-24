import SectionConjecture.AbelianVarieties.GoodReduction
import OAI.NumberTheory.Transcendence.Geo.An.SmoothLift

/-!
# Points of a good model over a Henselian local ring

A good model `𝒜` is smooth over `O`, so every point of `𝒜` over the residue field of a Henselian
local `O`-algebra `R` lifts to an `R`-point (EGA IV₄, Théorème 18.5.17). This is
`AlgebraicGeometry.Scheme.Hom.SmoothAt.exists_lift_henselian` of openai/math, for the points of
`𝒜.sch` over `Spec O`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace SectionConjecture

variable {k : Type} [Field k] {A : SAV.AbVar k} {O : ValuationSubring k} (𝒜 : A.GoodModel O)

/-- **Points over the residue field of a Henselian local ring lift**: for a Henselian local ring
`R` over `O`, the reduction `𝒜(R) → 𝒜(κ_R)` is surjective, since `𝒜` is smooth over `O`. -/
theorem _root_.SAV.AbVar.GoodModel.exists_pointMap_residue_eq {R : Type} [CommRing R]
    [HenselianLocalRing R] (f : O →+* R) (τ : 𝒜.PointOf ((IsLocalRing.residue R).comp f)) :
    ∃ t : 𝒜.PointOf f, 𝒜.pointMap (IsLocalRing.residue R) rfl t = τ := by
  let x : 𝒜.sch.left.pt (IsLocalRing.ResidueField R) := ⟨(Additive.toMul τ).left⟩
  let y : (Spec (.of O)).pt R := ⟨Spec.map (CommRingCat.ofHom f)⟩
  have he : 𝒜.sch.hom.pt x = y.map (IsLocalRing.residue R) := by
    refine Scheme.pt.ext ?_
    change (Additive.toMul τ).left ≫ 𝒜.sch.hom =
      Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)) ≫ Spec.map (CommRingCat.ofHom f)
    rw [Over.w (Additive.toMul τ), ← Spec.map_comp]
    rfl
  obtain ⟨z, hz, hzy⟩ := (Scheme.Hom.smoothAt 𝒜.sch.hom x.support).exists_lift_henselian
    IsLocalRing.residue_surjective he
  refine ⟨Additive.ofMul (Over.homMk z.hom (congrArg Scheme.pt.hom hzy)), ?_⟩
  apply Additive.toMul.injective
  exact Over.OverMorphism.ext (congrArg Scheme.pt.hom hz)

end SectionConjecture
