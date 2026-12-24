import SectionConjecture.AbelianVarieties.GoodReduction
import OAI.AlgebraicGeometry.AbelianScheme.HomExtension
import SectionConjecture.Standard.NeronExtension

/-!
# The Néron mapping property for an abelian scheme over a DVR

In the choice of good models in draft §2 (`intnorms.tex` l.3–8), the source of the Abel map
is a smooth curve. The mapping property extends this map to the models.
-/

open AlgebraicGeometry CategoryTheory

namespace SectionConjecture

variable {k : Type} [Field k] {O : ValuationSubring k} [IsDiscreteValuationRing O]

/-- **Standard result.** An abelian scheme over a discrete valuation ring is the Néron model
of its generic fibre. In particular every morphism from the generic fibre of a smooth scheme
to the generic fibre of the abelian scheme extends over the ring.
S. Bosch, W. Lütkebohmert and M. Raynaud, *Néron Models*, Springer 1990, §1.2, Definition 1
and Proposition 8.

Searched Mathlib, TauCeti and openai/math. In openai/math,
`AbelianScheme.HomExtension.neron_extension_of_abelian_hom` requires a homomorphism between
generic fibres of two abelian schemes. The Néron models in `FunctionFieldBSD.NeronModels`
are over curves over finite fields. Neither gives existence for smooth sources over a
general DVR. Uniqueness follows from `generic_fiber_map_injective` below. -/
theorem Standard.surjective_genericFibre_map_of_abelianScheme
    (X A : Over (Spec (.of O))) [Smooth X.hom] [GrpObj A] [IsCommMonObj A]
    [IsProper A.hom] [Smooth A.hom] [GeometricallyConnected A.hom] :
    Function.Surjective ((genericFibre O).map (X := X) (Y := A)) := by
  intro f
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap O k))) :=
    open OAI.AlgebraicGeometry.AbelianScheme in
    HomExtensionLocalRings.LocalRings.fraction_inclusion_isOpenImmersion
  have hf : f.left ≫ Limits.pullback.snd A.hom (Spec.map (CommRingCat.ofHom (algebraMap O k))) =
      Limits.pullback.snd X.hom (Spec.map (CommRingCat.ofHom (algebraMap O k))) := f.w
  obtain ⟨F, hF⟩ := NeronExtension.exists_extension_of_genericFibre X A _ rfl
    (f.left ≫ Limits.pullback.fst A.hom _) (by
      rw [Category.assoc, Limits.pullback.condition (f := A.hom), reassoc_of% hf,
        Limits.pullback.condition])
  refine ⟨F, Over.OverMorphism.ext ((cancel_mono (Limits.pullback.fst A.hom
    (Spec.map (CommRingCat.ofHom (algebraMap O k))))).mp ?_)⟩
  exact (OAI.AlgebraicGeometry.AbelianScheme.HomExtension.pullback_map_fst _ F).trans hF

/-- Extend a map from the generic fibre of a smooth scheme to an abelian variety with
good reduction, using the given identification of its generic fibre. -/
theorem _root_.SAV.AbVar.GoodModel.existsUnique_lift {A : SAV.AbVar k} (𝒜 : A.GoodModel O)
    {X : Over (Spec (.of O))} [Smooth X.hom] (f : (genericFibre O).obj X ⟶ A.sch) :
    ∃! g : X ⟶ 𝒜.sch, (genericFibre O).map g ≫ 𝒜.generic.hom = f := by
  obtain ⟨g, hg⟩ := Standard.surjective_genericFibre_map_of_abelianScheme X 𝒜.sch
    (f ≫ 𝒜.generic.inv)
  refine ⟨g, by simp [hg], ?_⟩
  intro g' hg'
  apply OAI.AlgebraicGeometry.AbelianScheme.HomExtension.generic_fiber_map_injective
    (K := k) X 𝒜.sch
  change (genericFibre O).map g' = (genericFibre O).map g
  rw [hg, ← hg', Category.assoc, Iso.hom_inv_id, Category.comp_id]

end SectionConjecture
