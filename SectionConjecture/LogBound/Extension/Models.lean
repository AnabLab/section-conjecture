import OAI.NumberTheory.Transcendence.MixedTate.AV.CoverageProper
import OAI.NumberTheory.Transcendence.MixedTate.AV.AffineTorsor
import SectionConjecture.LogBound.Extension.Sections

/-!
# The common model of abelian varieties

Use the same group object over Spec k in the ShaAV and MixedTate
libraries at the pinned OpenAI/math revision. The equivalence on points
is needed over coordinate algebras as well as over fields.
-/

open SAV AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence

namespace SectionConjecture.LogBound.Vertical

open AV

noncomputable section

variable {k : Type} [Field k] {R S : Type} [CommRing R] [Algebra k R]
  [CommRing S] [Algebra k S]

/-- The given k-algebra structure as a point over Spec k. -/
abbrev base (k R : Type) [Field k] [CommRing R] [Algebra k R] :=
  Sp.pt (algebraMap k R)

theorem base_map (f : R →ₐ[k] S) : (base k R).map f.toRingHom = base k S := by
  rw [base, Sp.pt_map]
  exact congrArg Sp.pt (RingHom.ext fun x => f.commutes x)

/-- The MixedTate group underlying the given ShaAV group object. -/
def model (G : AbVar k) : AGp (Sp k) :=
  have : IsSFT G.sch.hom := AGp.isSFT_of_over_field G.sch
  AGp.fromCommOver G.sch

theorem model_abVar (G : AbVar k) : (model G).AbVar :=
  (AGp.abVar_iff_of_field _).mpr
    (show IsProper G.sch.hom ∧ GeometricallyIntegral G.sch.hom from ⟨inferInstance, inferInstance⟩)

/-- The point equivalence uses the original group law. -/
def points (G : AbVar k) (R : Type) [CommRing R] [Algebra k R] :
    G.Point R ≃+ (model G).pt (base k R) where
  toEquiv := Additive.toMul.trans ((model G).evalOver (base k R))
  map_add' _ _ := rfl

theorem points_map (G : AbVar k) (f : R →ₐ[k] S) (x : G.Point R) :
    points G S (G.map f x) = (model G).map f.toRingHom (base_map f) (points G R x) := by
  apply AGp.pt.ext
  apply Scheme.pt.ext
  rfl

theorem points_symm (G : AbVar k) (f : R →ₐ[k] S) (x : (model G).pt (base k R)) :
    (points G S).symm ((model G).map f.toRingHom (base_map f) x) = G.map f ((points G R).symm x) := by
  apply (points G S).injective
  rw [AddEquiv.apply_symm_apply, points_map, AddEquiv.apply_symm_apply]

theorem affine_scheme {G : AbVar k} (C : Chart G) : IsSFT (spec k C.R).hom := by
  change IsSFT (Spec.map (CommRingCat.ofHom (algebraMap k C.R)))
  have : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap k C.R))) :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr (inferInstance : Algebra.FiniteType k C.R))
  exact IsSFT.mk

/-- MixedTate's affine lifting theorem, with the projection evaluated
in the original ShaAV chart. The group is not changed by the passage
through the category of separated finite type schemes. -/
theorem affine_lift {G : AbVar k} (E : (model G).VecExt) (C : Chart G) :
    ∃ z : E.total.pt (base k C.R),
      (points G C.R).symm (E.p.pt _ z) = Additive.ofMul C.inclusion := by
  have := affine_scheme C
  let X : SFT (Sp k) := ⟨(spec k C.R).left, (spec k C.R).hom⟩
  have : IsAffine X.X := by
    change IsAffine (Spec (.of C.R))
    infer_instance
  let j : X ⟶ (model G).alg := ⟨C.inclusion.left, C.inclusion.w⟩
  obtain ⟨σ, hσ⟩ := E.exists_lift_affine j
  let τ : spec k C.R ⟶ E.total.over := Over.homMk σ.hom σ.over
  have he : τ ≫ E.p.asOver = C.inclusion :=
    Over.OverMorphism.ext (congrArg SFT.Hom.hom hσ)
  refine ⟨E.total.evalOver (base k C.R) τ, ?_⟩
  apply (points G C.R).symm_apply_eq.mpr
  exact (AGp.evalOver_asOver (s := base k C.R) E.p τ).symm.trans
    (congrArg ((model G).evalOver (base k C.R)) he)

end
end SectionConjecture.LogBound.Vertical
