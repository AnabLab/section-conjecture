import OAI.NumberTheory.Transcendence.RingSh.SchemeModules
import OAI.NumberTheory.Transcendence.Geo.Proj.LineScheme
import OAI.NumberTheory.Transcendence.Geo.Proj.LineBC
import OAI.NumberTheory.Transcendence.ModSh.TensorOperations
import OAI.AlgebraicGeometry.Quotients.FiniteDescent.PicardPullbackId
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Tensor.LineBundles

/-!
# From `X.Line` to the Picard group of `X.Modules`

OAI Transcendence models a line bundle on a scheme `X` as `L : X.Line` (`LineBundle X.𝒪`,
the model of `AV.weilHeight`). OAI `HilbertConstruction` uses locally free rank-one
`X.Modules` with isomorphism classes `IsoClass X` (the model of the theorem of the cube).
The comparison `X.modEquivalence : ModSh X.𝒪 ≌ X.Modules` sends `L.toMod` to a sheaf of
modules `sheafOf L`.

* `nonempty_iso_iff`: `L.toMod ≅ M.toMod` iff `L.Isomorphic M` (a stalkwise bijective
  morphism is multiplication by a unit).
* `tensorEquiv`: `L.toMod ⊗ M.toMod ≅ (L * M).toMod` (multiplication).
* `pullbackIso`: `f^* (sheafOf L) ≅ sheafOf (f.lineMap L)` (`mapLine` is a base change).
* `toLineBundle`, `toPic`: the line bundle `sheafOf L` and the homomorphism
  `X.Line →* IsoClass X`, with `toPic_eq_iff` (injective on isomorphism classes) and
  `toPic_lineMap` (natural for pullback).
-/

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence
open scoped RingSh.Realization

namespace SectionConjecture.AV.Bridge

section Iso

variable {X : Type} [TopologicalSpace X] {R : RingSh (TopSite X)}

/-- Multiplication by a unit `u`, from `L` to `principal R u * L`. -/
noncomputable def mulHom (u : R.Rawˣ) (L : LineBundle R) :
    L.toMod.Hom (LineBundle.principal R u * L).toMod where
  stalk p := LinearMap.mulLeft (R p) (u.val p)
  good := Sheets.map_of_regAt fun _ _ hs =>
    (LineBundle.regAt_principal_mul (u := u) (L := L)).mpr hs

theorem bijective_mulHom (u : R.Rawˣ) (L : LineBundle R) (p : X) :
    Function.Bijective (mulHom u L p) :=
  (LineBundle.isUnit_apply u p).unit.mulLeft_bijective

/-- Isomorphic line bundles have isomorphic modules. -/
theorem nonempty_iso_of_isomorphic {L M : LineBundle R} (h : L.Isomorphic M) :
    Nonempty (L.toMod ≅ M.toMod) := by
  obtain ⟨u, rfl⟩ := h
  exact ⟨(ModSh.Equiv.ofBijective (mulHom u L) (bijective_mulHom u L)).toIso⟩

/-- A morphism of the modules of two line bundles which is bijective on stalks comes from an
isomorphism of line bundles. -/
theorem isomorphic_of_bijective {L M : LineBundle R} (e : L.toMod.Hom M.toMod)
    (he : ∀ p, Function.Bijective (e p)) : L.Isomorphic M := by
  let e' : ∀ p, R p →ₗ[R p] R p := fun p => e p
  let c : R.Raw := fun p => e' p 1
  have hc (p : X) (a : R p) : e' p a = a * c p := by
    have := (e' p).map_smul a 1
    rw [smul_eq_mul, mul_one] at this
    exact this
  have hu : IsUnit c := Pi.isUnit_iff.mpr fun p => by
    obtain ⟨a, ha⟩ := (he p).2 (1 : R p)
    change e' p a = 1 at ha
    rw [hc] at ha
    exact isUnit_iff_exists_inv.mpr ⟨a, by rw [mul_comm]; exact ha⟩
  refine ⟨hu.unit, LineBundle.ext_frame fun x => ?_⟩
  obtain ⟨v, hv⟩ := L.exists_frame x
  refine ⟨hu.unit * v, ?_, ?_⟩
  · rw [Units.val_mul]
    exact (LineBundle.regAt_principal_mul (u := hu.unit) (L := L)).mpr hv
  · have := ModSh.Hom.regAt e (x := x) (s := v.val)
      (show L.toMod.RegAt x v.val from hv)
    refine LineBundle.RegAt.congr this (Filter.Eventually.of_forall fun y => ?_)
    change e' y (v.val y) = (hu.unit.val * v.val) y
    rw [hc, IsUnit.unit_spec, mul_comm]
    rfl

/-- Line bundles are isomorphic iff their modules are. -/
theorem nonempty_iso_iff {L M : LineBundle R} :
    Nonempty (L.toMod ≅ M.toMod) ↔ L.Isomorphic M := by
  refine ⟨fun ⟨e⟩ => isomorphic_of_bijective e.hom ?_, nonempty_iso_of_isomorphic⟩
  exact (ModSh.isIso_iff_bijective e.hom).mp (inferInstanceAs (IsIso e.hom))

/-- The multiplication pairing `L × M → L * M`. -/
noncomputable def mulPairing (L M : LineBundle R) :
    L.toMod.Pairing M.toMod (L * M).toMod where
  stalk p := LinearMap.mul (R p) (R p)
  good := Sheets.map₂_of_regAt fun _ _ _ hs ht =>
    LineBundle.RegAt.mul (L := L) (M := M) hs ht

/-- `L.toMod ⊗ M.toMod ≅ (L * M).toMod`. -/
noncomputable def tensorEquiv (L M : LineBundle R) :
    (L.toMod.tensor M.toMod).Equiv (L * M).toMod :=
  ModSh.Equiv.ofBijective (mulPairing L M).lift fun p => by
    have : (mulPairing L M).lift p = (TensorProduct.lid (R p) (R p)).toLinearMap :=
      TensorProduct.ext' fun _ _ => rfl
    rw [this]
    exact (TensorProduct.lid (R p) (R p)).bijective

end Iso

section Scheme

variable {X Y : Scheme.{0}}

/-- The sheaf of modules of `L : X.Line`. -/
noncomputable abbrev sheafOf (L : X.Line) : X.Modules :=
  X.modFunctor.obj L.toMod

theorem nonempty_sheafOf_iso_iff {L M : X.Line} :
    Nonempty (sheafOf L ≅ sheafOf M) ↔ L.Isomorphic M := by
  rw [← nonempty_iso_iff]
  exact ⟨fun ⟨e⟩ => ⟨X.modEquivalence.fullyFaithfulFunctor.preimageIso e⟩,
    fun ⟨e⟩ => ⟨X.modFunctor.mapIso e⟩⟩

/-- Pullback of the sheaf of `L` is the sheaf of the pullback of `L`. -/
noncomputable def pullbackIso (f : X ⟶ Y) (L : Y.Line) :
    (Scheme.Modules.pullback f).obj (sheafOf L) ≅ sheafOf (f.lineMap L) :=
  @asIso _ _ _ _ (ModSh.Map.schemePullArrow (f := f) (f.map𝒪.mapLine L))
    ((ModSh.Map.isIso_schemePullArrow (f := f) (f.map𝒪.mapLine L)).mpr
      (f.map𝒪.isBC_mapLine L))

/-- The sheaf of the trivial line bundle is the structure sheaf. -/
noncomputable def sheafOfOneIso (X : Scheme.{0}) :
    sheafOf (1 : X.Line) ≅ SheafOfModules.unit X.ringCatSheaf :=
  X.modUnitIso

/-- The topology of opens of `X`, on the site `TopSite X`. -/
noncomputable abbrev topJ (X : Scheme.{0}) : GrothendieckTopology (TopSite X).Obj :=
  Opens.grothendieckTopology X

/-- The structure sheaf of `X`, as a sheaf of commutative rings on the site `TopSite X`. -/
noncomputable abbrev sheafCR (X : Scheme.{0}) : Sheaf (topJ X) CommRingCat :=
  X.sheaf

/-- `X.ringRealization`, seen over `sheafCR X`. -/
noncomputable def realizationCR (X : Scheme.{0}) :
    RingSh.Realization X.𝒪 (RingSh.Realization.asRingSheaf (sheafCR X)) :=
  X.ringRealization

/-- The sheaf of `L * M` is the tensor product of the sheaves of `L` and `M`. -/
noncomputable def tensorIso (L M : X.Line) :
    OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Tensor.ProductSheaf.tensorModule
      (sheafOf L) (sheafOf M) ≅ sheafOf (L * M) :=
  RingSh.Realization.tensorComparison (realizationCR X) L.toMod M.toMod
      (RingSh.Realization.modSheafifyAdj (sheafCR X)) ≪≫
    X.modFunctor.mapIso (tensorEquiv L M).toIso

/-- The `HilbertConstruction` line bundle of `L : X.Line`; its sheaf is
`X.modFunctor.obj L.toMod`. -/
noncomputable def toLineBundle (L : X.Line) :
    OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Line.Bundles.LineBundle X where
  sheaf := sheafOf L
  locallyTrivial x := by
    obtain ⟨u, hu⟩ := L.exists_frame x
    obtain ⟨U', hxU, hU⟩ := hu.exists_regOn
    let U : X.Opens := U'
    refine ⟨U, hxU, ?_⟩
    have hr : (U.ι.lineMap L).Reg (Units.map U.ι.rawMap.toMonoidHom u).val :=
      LineBundle.RegOn.pull_ι (U := U) hU
    have h1 : (U.ι.lineMap L).Isomorphic 1 := by
      rw [hr.eq_principalLine]
      exact ⟨(Units.map U.ι.rawMap.toMonoidHom u)⁻¹, by rw [map_inv, inv_mul_cancel]⟩
    obtain ⟨e⟩ := nonempty_sheafOf_iso_iff.mpr h1
    exact ⟨pullbackIso U.ι L ≪≫ e ≪≫ sheafOfOneIso _⟩

end Scheme

open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Line.Bundles in
/-- The class map `X.Line → Pic X`, a group homomorphism. -/
noncomputable def toPic (X : Scheme.{0}) : X.Line →* LineBundle.IsoClass X where
  toFun L := LineBundle.classOf (toLineBundle L)
  map_one' := Quotient.sound ⟨sheafOfOneIso X⟩
  map_mul' L M := (Quotient.sound ⟨(tensorIso L M).symm⟩ :
    LineBundle.classOf (toLineBundle (L * M)) =
      LineBundle.classOf ((toLineBundle L).tensor (toLineBundle M)))

variable {X Y : Scheme.{0}}

theorem toPic_apply (L : X.Line) :
    toPic X L =
      OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Line.Bundles.LineBundle.classOf
        (toLineBundle L) :=
  rfl

/-- Injectivity on isomorphism classes. -/
theorem toPic_eq_iff {L M : X.Line} : toPic X L = toPic X M ↔ L.Isomorphic M :=
  ⟨fun h => nonempty_sheafOf_iso_iff.mp (Quotient.exact h),
    fun h => Quotient.sound (nonempty_sheafOf_iso_iff.mpr h)⟩

/-- Naturality for pullback. -/
theorem toPic_lineMap (f : X ⟶ Y) (L : Y.Line) :
    toPic X (f.lineMap L) =
      OAI.AlgebraicGeometry.Quotients.FiniteDescent.PicardPullbackId.Construction.PicardPullback.map
        f (toPic Y L) :=
  Quotient.sound ⟨(pullbackIso f L).symm⟩

end SectionConjecture.AV.Bridge
