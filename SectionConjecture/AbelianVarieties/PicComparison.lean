import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Pic
import SectionConjecture.AbelianVarieties.Cube.Bridge
import OAI.NumberTheory.Transcendence.Geo.Proj.TwistQC
import OAI.NumberTheory.Transcendence.Geo.ModSh.Pull
import OAI.NumberTheory.Transcendence.Geo.ModSh.TopMap

/-!
# Comparing the two Picard groups

The Picard scheme in `FunctionFieldBSD` uses classes in `X.Pic`, written additively.
The homogeneous Picard sheaf uses isomorphism classes of locally free rank-one sheaves
in `X.Modules`, written multiplicatively. The comparison `picClass` is a bijection that
takes addition to tensor product and commutes with pullback.

For surjectivity, transport a line bundle across `X.modEquivalence` and check freeness
of rank one on a trivializing cover. This supplies the inverse direction to the comparison
in `AbelianVarieties/Cube/Bridge.lean`.
-/

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence Function Filter Set
open scoped Topology RingSh.Realization

namespace SectionConjecture.AV.Bridge

/-- Freeness of rank one descends along the restriction to an open subscheme. -/
private theorem freeAt_of_isBC_ι {X : Scheme.{0}} (U : X.Opens) {M : ModSh X.𝒪}
    {M' : ModSh U.toScheme.𝒪} (u : ModSh.Map U.ι.map𝒪 M M') (hu : u.IsBC)
    (y : U.toScheme) (h : M'.FreeAt y Unit) : M.FreeAt (U.ι y) Unit := by
  have hφ : ∀ p, Bijective (U.ι.map𝒪 p) :=
    fun p => ConcreteCategory.bijective_of_isIso (U.ι.stalkMap p)
  have hub : ∀ p, Bijective (u p) := (u.isBC_iff_bijective hφ).mp hu
  obtain ⟨f, hf, hbf⟩ := h.unit
  have hs : M'.RegAt y (fun z => f z 1) := hf.regAt (U.toScheme.𝒪.regAt_one y)
  obtain ⟨m, hm⟩ := (hub y).2 (f y 1)
  obtain ⟨t, ht, rfl⟩ := M.exists_regAt m
  have he : ∀ᶠ z in 𝓝 y, u z (t (U.ι z)) = f z 1 := (u.regAt ht).eventuallyEq hs hm
  let g : ∀ x, X.𝒪 x →ₗ[X.𝒪 x] M x := fun x => LinearMap.toSpanSingleton _ _ (t x)
  have hg : X.𝒪.self.HomRegAt M (U.ι y) g := by
    filter_upwards [ht.eventually] with x hx a ha using ha.smul hx
  have hb : ∀ᶠ x in 𝓝 (U.ι y), Bijective (g x) := by
    rw [← U.ι.isOpenEmbedding.map_nhds_eq y, eventually_map]
    filter_upwards [he, hbf] with z hz hbz
    have hcomp : (u z) ∘ (g (U.ι z)) = (f z) ∘ (U.ι.map𝒪 z) := by
      funext a
      change u z (a • t (U.ι z)) = f z (U.ι.map𝒪 z a)
      rw [(u z).map_smulₛₗ, hz, ← map_smul, smul_eq_mul, mul_one]
    exact (Bijective.of_comp_iff' (hub z) _).mp (hcomp ▸ hbz.comp (hφ z))
  exact ModSh.FreeAt.of_bijective ⟨_, univ_mem, X.𝒪.freeOn_self _⟩ hg hb

/-- Every isomorphism class of line bundles comes from `X.Line`. -/
theorem toPic_surjective (X : Scheme.{0}) : Function.Surjective (toPic X) := by
  intro q
  induction q using Quotient.inductionOn with | _ N =>
  let M : ModSh X.𝒪 := X.modEquivalence.inverse.obj N.sheaf
  let eM : X.modFunctor.obj M ≅ N.sheaf := X.modEquivalence.counitIso.app N.sheaf
  have hM : ∀ x, M.FreeAt x Unit := by
    intro x
    obtain ⟨U, hxU, ⟨e⟩⟩ := N.locallyTrivial x
    let u := U.ι.map𝒪.unitMod M
    have hu : u.IsBC := U.ι.map𝒪.isBC_unitMod M
    have := (ModSh.Map.isIso_schemePullArrow (f := U.ι) u).mpr hu
    let e' := (asIso (ModSh.Map.schemePullArrow (f := U.ι) u)).symm ≪≫
      (Scheme.Modules.pullback U.ι).mapIso eM ≪≫ e ≪≫ (sheafOfOneIso _).symm
    let i := U.toScheme.modEquivalence.fullyFaithfulFunctor.preimageIso e'
    have hfree : (U.ι.map𝒪.pullMod M).FreeAt ⟨x, hxU⟩ Unit :=
      ((1 : U.toScheme.Line).freeAt ⟨x, hxU⟩).of_bijective (ModSh.Hom.homRegAt i.inv _)
        (.of_forall ((ModSh.isIso_iff_bijective i.inv).mp inferInstance))
    exact freeAt_of_isBC_ι U u hu ⟨x, hxU⟩ hfree
  obtain ⟨L, ⟨eL⟩⟩ := ModSh.exists_lineBundle_iff.mpr hM
  exact ⟨L, Quotient.sound ⟨X.modFunctor.mapIso eL.toIso ≪≫ eM⟩⟩

variable {X Y : Scheme.{0}}

section PicClass

open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Line.Bundles

/-- The `HilbertConstruction` class of an additive Picard class. -/
noncomputable def picClass (c : X.Pic) : LineBundle.IsoClass X := toPic X c.rep

/-- On the class of a line bundle this is the original comparison map. -/
theorem picClass_pic (L : X.Line) : picClass (X.pic L) = toPic X L :=
  toPic_eq_iff.mpr (X.pic_eq.mp (X.pic_rep _))

/-- Isomorphic sheaves come from the same class in `X.Pic`. -/
theorem picClass_injective : Function.Injective (picClass (X := X)) := by
  intro a b h
  obtain ⟨L, rfl⟩ := X.pic_surjective a
  obtain ⟨M, rfl⟩ := X.pic_surjective b
  rw [picClass_pic, picClass_pic] at h
  exact X.pic_eq.mpr (toPic_eq_iff.mp h)

/-- Every isomorphism class of invertible sheaves comes from `X.Pic`. -/
theorem picClass_surjective : Function.Surjective (picClass (X := X)) := fun q => by
  obtain ⟨L, h⟩ := toPic_surjective X q
  exact ⟨X.pic L, (picClass_pic L).trans h⟩

/-- Addition of Picard classes corresponds to tensor product. -/
theorem picClass_add (a b : X.Pic) : picClass (a + b) = picClass a * picClass b := by
  obtain ⟨L, rfl⟩ := X.pic_surjective a
  obtain ⟨M, rfl⟩ := X.pic_surjective b
  rw [← X.pic_mul, picClass_pic, picClass_pic, picClass_pic, map_mul]

/-- The zero Picard class corresponds to the structure sheaf. -/
theorem picClass_zero : picClass (0 : X.Pic) = LineBundle.trivialClass X :=
  (congrArg picClass X.pic_one.symm).trans
    ((picClass_pic 1).trans (Quotient.sound ⟨sheafOfOneIso X⟩))

/-- The class comparison commutes with pullback along any morphism of schemes. -/
theorem picClass_picMap (f : X ⟶ Y) (c : Y.Pic) :
    picClass (f.picMap c) = LineBundle.pullbackClass f (picClass c) := by
  obtain ⟨L, rfl⟩ := Y.pic_surjective c
  rw [Scheme.Hom.picMap_pic, picClass_pic, picClass_pic]
  exact Quotient.sound ⟨(pullbackIso f L).symm⟩

/-- Triviality along `f` in `Pic` is the normalization asked for by `DualData`. -/
theorem picMap_eq_zero_iff (f : X ⟶ Y) (c : Y.Pic) :
    f.picMap c = 0 ↔
      Nonempty (((toLineBundle c.rep).pullback f).sheaf ≅ structureModule X) := by
  rw [← picClass_injective.eq_iff, picClass_picMap, picClass_zero]
  exact ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

end PicClass

end SectionConjecture.AV.Bridge
