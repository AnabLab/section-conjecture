import SectionConjecture.PartI.LocalCovers
import SectionConjecture.AbelianVarieties.GoodReduction
import SectionConjecture.Foundations.AbVarBridge
import SectionConjecture.Foundations.AbelJacobiBaseChange
import SectionConjecture.Standard.ConnectedEtale
import SectionConjecture.Standard.NeronMapping

/-!
# Good models for the local covers (#557, item L1)

Draft §2, `intnorms.tex` l.3–8: "Let `X/k` be a smooth proper geometrically connected curve of
genus `g ≥ 2` with good reduction. Fix `z ∈ X(k)`, write `A = J_X` for the Jacobian and use the
Abel embedding `ι : X ↪ A` based at `z`. The good models are `𝒳, 𝒜` over `O_k`, with the closed
immersion denoted again by `ι`."

`LocalCover.GoodModels 𝒥 z O` bundles a good model `𝒳` of `X`, a good model `𝒜` of the Jacobian
`𝒥.J`, and a morphism `𝒳 → 𝒜` whose generic fibre is the Abel embedding based at `z`. Later
steps take it as a parameter. `LocalCover.exists_goodModels` says that it exists when `X` has
good reduction over a discrete valuation ring.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry

namespace SectionConjecture

variable {k : Type} [Field k]

theorem spec_algebraMap_self : Spec.map (CommRingCat.ofHom (algebraMap k k)) = 𝟙 _ := by
  rw [Algebra.algebraMap_self]
  exact Spec.map_id _

/-- Base change along the identity of `k`: `Y_k ≅ Y`. -/
def baseChangeSelfIso (Y : Over (Spec (.of k))) : (baseChangeOver k k).obj Y ≅ Y :=
  have : IsIso (Spec.map (CommRingCat.ofHom (algebraMap k k))) := by
    rw [spec_algebraMap_self]
    infer_instance
  Over.isoMk (asIso (pullback.fst Y.hom (Spec.map (CommRingCat.ofHom (algebraMap k k))))) (by
    change pullback.fst _ _ ≫ Y.hom = pullback.snd _ _
    rw [pullback.condition, spec_algebraMap_self, Category.comp_id])

namespace LocalCover

variable {X : SmoothProjCurve k} (𝒥 : X.AbelJacobiSystem)

/-- `A = J_k ≅ J`. -/
def jacSelfIso : (jac 𝒥 k).toOver ≅ (ofTC 𝒥.J).sch :=
  baseChangeSelfIso 𝒥.J.toOver

/-- `X_k ≅ X`. -/
def curveSelfIso : X.baseChange k ≅ X.toOver :=
  baseChangeSelfIso X.toOver

end LocalCover

namespace LocalCover

variable {X : SmoothProjCurve k} (𝒥 : X.AbelJacobiSystem) (z : X.Point k)

/-- **Good models for the local covers** (draft §2 l.6–8): a good model `𝒳` of the curve, a good
model `𝒜` of its Jacobian, and the Abel embedding based at `z` extended to `𝒳 → 𝒜`. -/
structure GoodModels (O : ValuationSubring k) where
  /-- The smooth proper model `𝒳` of `X`. -/
  curve : X.GoodModel O
  /-- The abelian-scheme model `𝒜` of the Jacobian. -/
  jac : (ofTC 𝒥.J).GoodModel O
  /-- The Abel embedding on the models. -/
  abel : curve.sch ⟶ jac.sch
  /-- The generic fibre of `abel` is the Abel embedding `ι` based at `z`. -/
  abel_generic : (genericFibre O).map abel ≫ jac.generic.hom =
    curve.generic.hom ≫ (curveSelfIso (X := X)).inv ≫ abelEmbedding 𝒥 z ≫ (jacSelfIso 𝒥).hom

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
/-- **Good models exist** for a curve with good reduction over a discrete valuation ring. Let
`𝒳` be a smooth proper model of `X`. Then `Pic⁰_{𝒳/O}` is an abelian scheme with generic fibre
the Jacobian (S. Bosch, W. Lütkebohmert, M. Raynaud, *Néron Models*, Springer 1990, §9.4,
Proposition 4). An abelian scheme over a DVR is the Néron model of its generic fibre (*loc. cit.*,
§1.2, Proposition 8), so the Abel embedding `X → J` extends uniquely to `𝒳 → Pic⁰_{𝒳/O}` by the
Néron mapping property (*loc. cit.*, §1.2, Definition 1), because `𝒳` is smooth over `O`. -/
theorem exists_goodModels {O : ValuationSubring k} [IsDiscreteValuationRing O]
    (h : X.HasGoodReduction O) : Nonempty (GoodModels 𝒥 z O) := by
  obtain ⟨𝒜⟩ := h.jacobian
  have := jacobianIso_isMonHom 𝒥 z
  let ℬ : (ofTC 𝒥.J).GoodModel O :=
    { sch := 𝒜.sch
      generic := 𝒜.generic ≪≫ jacobianIso 𝒥 z
      isMonHom_generic := by
        change IsMonHom (𝒜.generic.hom ≫ (jacobianIso 𝒥 z).hom)
        infer_instance }
  obtain ⟨𝒳⟩ := h
  obtain ⟨f, hf, -⟩ := ℬ.existsUnique_lift (X := 𝒳.sch)
    (𝒳.generic.hom ≫ (curveSelfIso (X := X)).inv ≫ abelEmbedding 𝒥 z ≫ (jacSelfIso 𝒥).hom)
  exact ⟨⟨𝒳, ℬ, f, hf⟩⟩

end LocalCover

end SectionConjecture
