import SectionConjecture.PartI.LocalGoodModels
import SectionConjecture.Foundations.AbelJacobiBaseChange
import SectionConjecture.Standard.ConnectedEtale
import SectionConjecture.Standard.NeronMapping
import SectionConjecture.Standard.RelativePicard

/-!
# Existence of good models for the local Abel map

The proof uses the good reduction of the Jacobian and the Néron mapping property (draft §2,
`intnorms.tex` l.3–8). Keep those imports separate from the definition of `GoodModels` so
they do not affect instance synthesis in the statements about jets and local covers.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry

namespace SectionConjecture.LocalCover

variable {k : Type} [Field k] {X : SmoothProjCurve k} (𝒥 : X.AbelJacobiSystem) (z : X.Point k)

private def abVarSelfIso (A : AbelianVariety k) : (A.baseChange k).toOver ≅ A.toOver :=
  baseChangeSelfIso A.toOver

open scoped CategoryTheory.MonObj in
private theorem isMonHom_abVarSelfIso (A : AbelianVariety k) :
    IsMonHom (abVarSelfIso A).hom := by
  apply isMonHom_of_one_hom
  apply Over.OverMorphism.ext
  change η[(A.baseChange k).toOver].left ≫ SmoothProjCurve.baseChangeFst A k = η[A.toOver].left
  rw [unit_left_fst, spec_algebraMap_self, Category.id_comp]

/-- The two Jacobians agree by the universal property of the Albanese variety based at `z`. -/
def jacobianIso : X.jacobian.sch ≅ (ofTC 𝒥.J).sch :=
  (abVarSelfIso X.jacobian.toTC).symm ≪≫
    AbelianVariety.isoToOver ((X.isAlbanese_abelJacobi k z).uniqueUpToIso (𝒥.isAlbanese k z)) ≪≫
    abVarSelfIso 𝒥.J

/-- The comparison of Jacobians preserves the group structures. -/
theorem jacobianIso_isMonHom : IsMonHom (jacobianIso 𝒥 z).hom := by
  let e := (X.isAlbanese_abelJacobi k z).uniqueUpToIso (𝒥.isAlbanese k z)
  change IsMonHom ((abVarSelfIso X.jacobian.toTC).inv ≫
    (AbelianVariety.isoToOver e).hom ≫ (abVarSelfIso 𝒥.J).hom)
  have := isMonHom_abVarSelfIso X.jacobian.toTC
  have := isMonHom_abVarSelfIso 𝒥.J
  have : IsMonHom (AbelianVariety.isoToOver e).hom := by
    rw [AbelianVariety.isoToOver_hom]
    infer_instance
  infer_instance

open scoped CategoryTheory.Obj in
/-- **The Abel map extends on the given smooth proper model.** Let
`𝒳` be a smooth proper model of `X`. Then `Pic⁰_{𝒳/O}` is an abelian scheme with generic fibre
the Jacobian (S. Bosch, W. Lütkebohmert, M. Raynaud, *Néron Models*, Springer 1990, §9.4,
Proposition 4). An abelian scheme over a DVR is the Néron model of its generic fibre (*loc. cit.*,
§1.2, Proposition 8), so the Abel embedding `X → J` extends uniquely to `𝒳 → Pic⁰_{𝒳/O}` by the
Néron mapping property (*loc. cit.*, §1.2, Definition 1), because `𝒳` is smooth over `O`. -/
theorem exists_goodModels_for {O : ValuationSubring k} [IsDiscreteValuationRing O]
    [PerfectField (IsLocalRing.ResidueField O)]
    (𝒳 : X.GoodModel O) : ∃ 𝒢 : GoodModels 𝒥 z O, 𝒢.curve = 𝒳 := by
  have h : X.HasGoodReduction O := ⟨𝒳⟩
  obtain ⟨𝒜⟩ := h.jacobian
  have := jacobianIso_isMonHom 𝒥 z
  let ℬ : (ofTC 𝒥.J).GoodModel O :=
    { sch := 𝒜.sch
      generic := 𝒜.generic ≪≫ jacobianIso 𝒥 z
      isMonHom_generic := by
        change IsMonHom (𝒜.generic.hom ≫ (jacobianIso 𝒥 z).hom)
        infer_instance }
  obtain ⟨f, hf, -⟩ := ℬ.existsUnique_lift (X := 𝒳.sch)
    (𝒳.generic.hom ≫ (curveSelfIso (X := X)).inv ≫ abelEmbedding 𝒥 z ≫ (jacSelfIso 𝒥).hom)
  exact ⟨⟨𝒳, ℬ, f, hf⟩, rfl⟩

/-- **Good models exist** for a curve with good reduction over a discrete valuation ring. -/
theorem exists_goodModels {O : ValuationSubring k} [IsDiscreteValuationRing O]
    [PerfectField (IsLocalRing.ResidueField O)]
    (h : X.HasGoodReduction O) : Nonempty (GoodModels 𝒥 z O) := by
  obtain ⟨𝒳⟩ := h
  obtain ⟨𝒢, -⟩ := exists_goodModels_for 𝒥 z 𝒳
  exact ⟨𝒢⟩

end SectionConjecture.LocalCover
