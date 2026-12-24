import SectionConjecture.PartI.LocalCovers
import SectionConjecture.AbelianVarieties.GoodReduction
import SectionConjecture.Foundations.AbVarBridge
/-!
# Good models for the local covers (#557, item L1)

Draft §2, `intnorms.tex` l.3–8: "Let `X/k` be a smooth proper geometrically connected curve of
genus `g ≥ 2` with good reduction. Fix `z ∈ X(k)`, write `A = J_X` for the Jacobian and use the
Abel embedding `ι : X ↪ A` based at `z`. The good models are `𝒳, 𝒜` over `O_k`, with the closed
immersion denoted again by `ι`."

`LocalCover.GoodModels 𝒥 z O` bundles a good model `𝒳` of `X`, a good model `𝒜` of the Jacobian
`𝒥.J`, and a morphism `𝒳 → 𝒜` whose generic fibre is the Abel embedding based at `z`. Later
steps take it as a parameter. `LocalCover.exists_goodModels` in `LocalGoodModelsExistence.lean`
constructs it when `X` has good reduction over a discrete valuation ring.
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

end LocalCover

end SectionConjecture
