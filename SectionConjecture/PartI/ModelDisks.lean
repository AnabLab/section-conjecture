import SectionConjecture.PartI.GenericValuation
import SectionConjecture.PartI.ChartDisk
import SectionConjecture.PartI.ChartHorizontal
import SectionConjecture.PartI.ChartVertical
import SectionConjecture.PartI.SpecialFibrePoints
import SectionConjecture.PartI.ChartSection
import OAI.ArithmeticGeometry.Models.SpreadingOut.SmoothGeometricIntegrality
import OAI.NumberTheory.Transcendence.Shared.Smooth

/-!
# The residue disks of a good model (step D3.8 of #869, the geometric part)

Let `F/ℂ_p` be the function field of a curve `X` with a good model `𝒳` over `𝒪_{ℂ_p}`, and `O_Y`
the valuation of the generic point `ξ` of the special fibre `𝒳_s`
(`GoodModel.IsSpecialFibreValuation`, `GenericValuation.lean`). Its residue field `F_0` is the
function field of `𝒳_s` over `κ = 𝔽̄_p`, so the places `P` of `F_0` are the closed points `x` of
`𝒳_s`.

`exists_modelDisks` gives, for each such `x`, the residue disk `]x[` of D3.8 as a `ResidueDisk`
(`MetroResidueDisk.lean`): the subring `R = 𝒪_{𝒳,x}` of `F`, a coordinate `t ∈ R` and the
expansion `R → 𝒪_{ℂ_p}[[T]]` in `t`. It also records what the proof of D3.8
(`exists_residueDisks_kummer`, `MetroDisks.lean`) needs about them:

* the residue `t̄` of `t` is a uniformizer at `P`;
* the expansion reduces to the `t̄`-adic expansion at `P`: for `g ∈ R` with expansion
  `Σ g_i T^i`, `ḡ − Σ_{i<m} ḡ_i t̄^i` vanishes to order `m` at `P`;
* for `f ∈ F^×` with `|f|_Y = 1` and `div f ∈ p^N Div(F)`, there is a local frame
  `a = f h^{p^N} ∈ R` with `|h|_Y = 1`, whose residue `ā` is a unit at `P`;
* the disks are disjoint: a valuation subring over `𝒪_{ℂ_p}` that contains the rings of two
  different disks is `O_Y`.

The count of the zeros of `df̄/f̄` (`LogDifferential.lean`) and these properties together prove
D3.8.

`exists_modelDisks` is proved here from five parts, stated with the local rings `𝒪_{𝒳,x} ⊂ F`
(`GoodModel.localSubring`, built from the map `φ : Spec O_Y → 𝒳` of `IsSpecialFibreValuation`)
and the relation "`P` is centred at `x`" (`GoodModel.IsCentre`):
* (a) `exists_isCentre`: every place of `F_0` is centred at a closed point of `𝒳_s`;
* (a′) `eq_of_isCentre`: a point is the centre of at most one place;
* (b) `exists_residueDisk_eq_localSubring`: the residue disk with `R = 𝒪_{𝒳,x}` at a closed
  point `x`. It is proved from a standard étale chart at `x` (`exists_standardEtaleChart`, the
  geometry) and `exists_residueDisk_of_standardEtale` (`ChartDisk.lean`, the algebra: Hensel
  lifting and reduction modulo `𝔪`). The chart is assembled from its parts: smoothness, the
  relative dimension, the Nullstellensatz at `x`, the prime of `ξ`, and the stalks of `Spec S`;
* (c) `exists_isUnit_localSubring`: the frame `f h^{p^N}`, a unit of `𝒪_{𝒳,x}`;
* (d) `eq_of_le_localSubring`: a valuation ring over `𝒪_{ℂ_p}` that contains the local rings at
  two different points of `𝒳_s` is `O_Y`.

Parts (a), (a′) and (d) are proved here. They use that `𝒳_s` is a smooth curve over `κ` with
function field `F_0` (`SpecialFibrePoints.lean`), and that `𝒳` is proper over `𝒪_{ℂ_p}`: a morphism
`Spec F → 𝒳` has at most one extension to `Spec W` (`GoodModel.eq_of_extends`), and `𝒪_P` has a
centre on `𝒳`.
-/

noncomputable section

open IsLocalRing AlgebraicGeometry CategoryTheory

namespace SectionConjecture

variable (p : ℕ) [Fact p.Prime]

namespace SmoothProjCurve.GoodModel

variable {p} {F : Type} [Field F] [Algebra ℂ_[p] F] {X : SmoothProjCurve ℂ_[p]}

/-- **The map `φ : Spec O_Y → 𝒳` of `IsSpecialFibreValuation`.** `IsSpecialFibreValuation 𝒳 η O_Y`
says that some `φ` has these three properties (`isSpecialFibreValuation_iff`):
* it extends the generic point `Spec F → 𝒳`;
* it maps the closed point of `Spec O_Y` to a point `ξ` that specializes to every point of the
  special fibre, the generic point of `𝒳_s`;
* its map of stalks `𝒪_{𝒳,ξ} → O_Y` is an isomorphism. -/
def IsSpecialFibreMap (𝒳 : X.GoodModel (PadicComplexInt p)) (η : SAV.spec ℂ_[p] F ⟶ X.toOver)
    (OY : OverInt p F) (φ : Spec (.of OY.1) ⟶ 𝒳.sch.left) : Prop :=
  Spec.map (CommRingCat.ofHom (algebraMap OY.1 F)) ≫ φ = 𝒳.genericPoint η ∧
    (∀ x : 𝒳.sch.left, 𝒳.sch.hom.base x = IsLocalRing.closedPoint (PadicComplexInt p) →
      φ.base (IsLocalRing.closedPoint OY.1) ⤳ x) ∧
    IsIso (φ.stalkMap (IsLocalRing.closedPoint OY.1))

theorem isSpecialFibreValuation_iff (𝒳 : X.GoodModel (PadicComplexInt p))
    (η : SAV.spec ℂ_[p] F ⟶ X.toOver) (OY : OverInt p F) :
    𝒳.IsSpecialFibreValuation η OY ↔ ∃ φ, 𝒳.IsSpecialFibreMap η OY φ :=
  Iff.rfl

open Classical in
/-- **The local ring `𝒪_{𝒳,x}` as a subring of `F`.** Let `φ : Spec O_Y → 𝒳` map the closed
point to `ξ`. For a point `x` with `ξ ⤳ x`, that is, a point of the special fibre, this is the
image of `𝒪_{𝒳,x} → 𝒪_{𝒳,ξ} → O_Y ⊂ F`: generization, then the map of stalks of `φ`. For other
`x`, where it is not used, it is `⊥`. -/
def localSubring {𝒳 : X.GoodModel (PadicComplexInt p)} {OY : OverInt p F}
    (φ : Spec (.of OY.1) ⟶ 𝒳.sch.left) (x : 𝒳.sch.left) : Subring F :=
  if h : φ.base (IsLocalRing.closedPoint OY.1) ⤳ x then
    ((𝒳.sch.left.presheaf.stalkSpecializes h ≫ φ.stalkMap (IsLocalRing.closedPoint OY.1) ≫
      (stalkClosedPointIso (.of OY.1)).hom).hom.range).map OY.1.subtype
  else ⊥

theorem localSubring_le {𝒳 : X.GoodModel (PadicComplexInt p)} {OY : OverInt p F}
    (φ : Spec (.of OY.1) ⟶ 𝒳.sch.left) (x : 𝒳.sch.left) :
    localSubring φ x ≤ OY.1.toSubring := by
  unfold localSubring
  split_ifs
  · rintro _ ⟨y, -, rfl⟩
    exact y.2
  · exact bot_le

/-- **The place `P` of `F_0` is centred at `x`**: the residues in `F_0` of the elements of
`𝒪_{𝒳,x}` (`localSubring`) are integral at `P`. For a closed point `x` of the special fibre these
residues form `𝒪_{𝒳_s,x}`, so this says that `P` is the place of `F_0` at `x`. -/
def IsCentre {𝒳 : X.GoodModel (PadicComplexInt p)} {OY : OverInt p F}
    (φ : Spec (.of OY.1) ⟶ 𝒳.sch.left) (x : 𝒳.sch.left)
    (P : TauCeti.Place (κ p) (ResidueField OY.1)) : Prop :=
  ∀ (g : F) (hg : g ∈ localSubring φ x), 0 ≤ P.ord (residue OY.1 ⟨g, localSubring_le φ x hg⟩)

/-! ### Morphisms `Spec W → 𝒳` that extend the generic point

Let `W` be a valuation subring of `F` over `𝒪_{ℂ_p}`, for example `O_Y`. A morphism `l : Spec W → 𝒳`
extends the generic point if its restriction to `Spec F` is `𝒳.genericPoint η`. The map `φ` of
`IsSpecialFibreMap` does, for `W = O_Y`. -/

section Extends

variable {𝒳 : X.GoodModel (PadicComplexInt p)} {η : SAV.spec ℂ_[p] F ⟶ X.toOver}

/-- `Spec F → Spec W` is dominant, for a valuation subring `W` of `F`. -/
theorem isDominant_specMap_algebraMap (W : ValuationSubring F) :
    IsDominant (Spec.map (CommRingCat.ofHom (algebraMap W F))) := by
  refine ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical (algebraMap W F)).mpr ?_⟩
  rw [(RingHom.injective_iff_ker_eq_bot (algebraMap W F)).mp Subtype.val_injective]
  exact bot_le

/-- A morphism `Spec W → 𝒳` that extends the generic point is a morphism over `𝒪_{ℂ_p}`. -/
theorem comp_hom_of_extends {W : OverInt p F} {l : Spec (.of W.1) ⟶ 𝒳.sch.left}
    (hl : Spec.map (CommRingCat.ofHom (algebraMap W.1 F)) ≫ l = 𝒳.genericPoint η) :
    l ≫ 𝒳.sch.hom = Spec.map (CommRingCat.ofHom (integralMap W.2)) := by
  have := isDominant_specMap_algebraMap W.1
  refine ext_of_isDominant (Spec.map (CommRingCat.ofHom (algebraMap W.1 F))) ?_
  have h1 : 𝒳.generic.inv.left ≫ Limits.pullback.snd 𝒳.sch.hom
      (Spec.map (CommRingCat.ofHom (algebraMap (PadicComplexInt p) ℂ_[p]))) = X.toOver.hom :=
    Over.w 𝒳.generic.inv
  have h2 : η.left ≫ X.toOver.hom = Spec.map (CommRingCat.ofHom (algebraMap ℂ_[p] F)) := Over.w η
  rw [← Category.assoc, hl, genericPoint, Category.assoc, Category.assoc,
    Limits.pullback.condition, reassoc_of% h1, reassoc_of% h2, ← Spec.map_comp, ← Spec.map_comp]
  rfl

/-- At most one morphism `Spec W → 𝒳` extends the generic point, since `𝒳` is separated over
`𝒪_{ℂ_p}`. -/
theorem eq_of_extends {W : OverInt p F} {l l' : Spec (.of W.1) ⟶ 𝒳.sch.left}
    (hl : Spec.map (CommRingCat.ofHom (algebraMap W.1 F)) ≫ l = 𝒳.genericPoint η)
    (hl' : Spec.map (CommRingCat.ofHom (algebraMap W.1 F)) ≫ l' = 𝒳.genericPoint η) : l = l' := by
  have := isDominant_specMap_algebraMap W.1
  exact ext_of_isDominant_of_isSeparated 𝒳.sch.hom
    ((comp_hom_of_extends hl).trans (comp_hom_of_extends hl').symm)
    (Spec.map (CommRingCat.ofHom (algebraMap W.1 F))) (hl.trans hl'.symm)

/-- The elements of `𝒪_{𝒳,x} ⊂ F` (`localSubring`) are the images of the germs at `x` under
`Scheme.stalkTo φ hx : 𝒪_{𝒳,x} → O_Y`. -/
theorem mem_localSubring_iff {OY : OverInt p F} {φ : Spec (.of OY.1) ⟶ 𝒳.sch.left}
    {x : 𝒳.sch.left} (hx : φ (closedPoint OY.1) ⤳ x) {g : F} :
    g ∈ localSubring φ x ↔ ∃ t, ((Scheme.stalkTo φ hx).hom t : F) = g := by
  rw [localSubring, dite_eq_left hx]
  constructor
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ⟨t, rfl⟩
  · rintro ⟨t, rfl⟩
    exact ⟨_, ⟨t, rfl⟩, rfl⟩

/-- A point specializing from the image of the closed point of `Spec OY` has a closed
specialization whose local subring is contained in the original local subring. -/
theorem exists_closed_specialization_localSubring_le {OY : OverInt p F}
    {φ : Spec (.of OY.1) ⟶ 𝒳.sch.left} (x : 𝒳.sch.left)
    (hx : φ.base (IsLocalRing.closedPoint OY.1) ⤳ x) :
    ∃ y : 𝒳.sch.left, φ.base (IsLocalRing.closedPoint OY.1) ⤳ y ∧
      IsClosed ({y} : Set 𝒳.sch.left) ∧ localSubring φ y ≤ localSubring φ x := by
  have : CompactSpace 𝒳.sch.left := QuasiCompact.compactSpace_of_compactSpace 𝒳.sch.hom
  obtain ⟨y, hy, hclosed⟩ := (isClosed_closure (s := ({x} : Set 𝒳.sch.left))).exists_closed_singleton
    ⟨x, subset_closure (Set.mem_singleton x)⟩
  have hxy : x ⤳ y := specializes_iff_mem_closure.mpr hy
  have hy' := hx.trans hxy
  refine ⟨y, hy', hclosed, fun g hg ↦ ?_⟩
  obtain ⟨a, ha⟩ := (mem_localSubring_iff hy').mp hg
  refine (mem_localSubring_iff hx).mpr ⟨(𝒳.sch.left.presheaf.stalkSpecializes hxy).hom a, ?_⟩
  exact (congrArg (fun f ↦ (f.hom a : F)) (Scheme.stalkSpecializes_stalkTo φ hx hxy)).trans ha

/-- If `W` contains `𝒪_{𝒳,x}`, then the generic point extends to a morphism `l : Spec W → 𝒳` that
maps the closed point to a generization of `x`: the composite `Spec W → Spec 𝒪_{𝒳,x} → 𝒳`. -/
theorem exists_extends_of_localSubring_le {OY : OverInt p F} {φ : Spec (.of OY.1) ⟶ 𝒳.sch.left}
    (hφ : Spec.map (CommRingCat.ofHom (algebraMap OY.1 F)) ≫ φ = 𝒳.genericPoint η)
    {x : 𝒳.sch.left} (hx : φ (closedPoint OY.1) ⤳ x) {W : OverInt p F}
    (hW : localSubring φ x ≤ W.1.toSubring) :
    ∃ l : Spec (.of W.1) ⟶ 𝒳.sch.left,
      Spec.map (CommRingCat.ofHom (algebraMap W.1 F)) ≫ l = 𝒳.genericPoint η ∧
        l (closedPoint W.1) ⤳ x := by
  let a : 𝒳.sch.left.presheaf.stalk x →+* W.1 :=
    (OY.1.subtype.comp (Scheme.stalkTo φ hx).hom).codRestrict W.1.toSubring
      fun t => hW ((mem_localSubring_iff hx).mpr ⟨t, rfl⟩)
  refine ⟨Spec.map (CommRingCat.ofHom a) ≫ 𝒳.sch.left.fromSpecStalk x, ?_, ?_⟩
  · rw [← hφ, ← Category.assoc, ← Spec.map_comp]
    conv_rhs => rw [← Scheme.specMap_stalkTo φ hx, ← Category.assoc, ← Spec.map_comp]
    rfl
  · exact 𝒳.sch.left.range_fromSpecStalk.le
      ⟨Spec.map (CommRingCat.ofHom a) (closedPoint W.1), rfl⟩

end Extends

/-! ### The special fibre of a good model is a curve

`SpecialFibrePoints.lean`, applied to the map `φ : Spec O_Y → 𝒳` of `IsSpecialFibreMap`. -/

section SpecialFibre

variable {𝒳 : X.GoodModel (PadicComplexInt p)} {η : SAV.spec ℂ_[p] F ⟶ X.toOver}
  {OY : OverInt p F} {φ : Spec (.of OY.1) ⟶ 𝒳.sch.left}

local instance (W : OverInt p F) : Algebra (PadicComplexInt p) W.1 := (integralMap W.2).toAlgebra

local instance (W : OverInt p F) : IsLocalHom (algebraMap (PadicComplexInt p) W.1) :=
  Standard.isLocalHom_integralMap W.2

/-- The residue field of a valuation subring `W` of `F` over `𝒪_{ℂ_p}` has transcendence degree at
most one over `κ`, since `F` is the function field of a curve. -/
theorem trdeg_residueField_overInt_le_one (hη : Flat η.left ∧ Mono η.left) (W : OverInt p F) :
    Algebra.trdeg (ResidueField (PadicComplexInt p)) (ResidueField W.1) ≤ 1 := by
  let : Algebra (PadicComplexInt p) F := ((algebraMap ℂ_[p] F).comp (algebraMap _ _)).toAlgebra
  have : IsScalarTower (PadicComplexInt p) ℂ_[p] F := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower (PadicComplexInt p) W.1 F := .of_algebraMap_eq fun _ => rfl
  exact ValuationRing.trdeg_residueField_le.trans (X.trdeg_le_one η hη)

/-- A morphism `Spec W → 𝒳` that extends the generic point maps the closed point into the special
fibre. -/
theorem apply_closedPoint_of_extends {W : OverInt p F} {l : Spec (.of W.1) ⟶ 𝒳.sch.left}
    (hl : Spec.map (CommRingCat.ofHom (algebraMap W.1 F)) ≫ l = 𝒳.genericPoint η) :
    𝒳.sch.hom (l (closedPoint W.1)) = closedPoint (PadicComplexInt p) :=
  SpecialFibre.apply_eq_closedPoint 𝒳.sch.hom l (comp_hom_of_extends hl) specializes_rfl

namespace IsSpecialFibreMap

/-- Every point of `𝒳_s` other than the generic point `ξ` is closed. -/
theorem isClosed_singleton (hφ : 𝒳.IsSpecialFibreMap η OY φ) (hη : Flat η.left ∧ Mono η.left)
    {x : 𝒳.sch.left} (hx : φ (closedPoint OY.1) ⤳ x) (hne : x ≠ φ (closedPoint OY.1)) :
    IsClosed ({x} : Set 𝒳.sch.left) :=
  SpecialFibre.isClosed_singleton 𝒳.sch.hom φ (comp_hom_of_extends hφ.1) hφ.2.1
    (trdeg_residueField_overInt_le_one hη OY) hx hne

/-- If `ξ ⤳ z ⤳ x`, then `z = ξ` or `z = x`. -/
theorem eq_or_eq_of_specializes (hφ : 𝒳.IsSpecialFibreMap η OY φ)
    (hη : Flat η.left ∧ Mono η.left) {z x : 𝒳.sch.left} (hz : φ (closedPoint OY.1) ⤳ z)
    (hzx : z ⤳ x) : z = φ (closedPoint OY.1) ∨ z = x :=
  SpecialFibre.eq_or_eq_of_specializes 𝒳.sch.hom φ (comp_hom_of_extends hφ.1) hφ.2.1
    (trdeg_residueField_overInt_le_one hη OY) hz hzx

/-- `𝒪_{𝒳,ξ} → O_Y` is bijective. -/
theorem bijective_stalkClosedPointTo (hφ : 𝒳.IsSpecialFibreMap η OY φ) :
    Function.Bijective (Scheme.stalkClosedPointTo φ).hom := by
  have := hφ.2.2
  have : IsIso (Scheme.stalkClosedPointTo φ) := by
    unfold Scheme.stalkClosedPointTo
    infer_instance
  exact ConcreteCategory.bijective_of_isIso _

/-- A valuation subring `V ≠ F_0` of `F_0` that contains the residues of the elements of `𝒪_{𝒳,x}`,
for a point `x` of `𝒳_s`, consists of these residues. -/
theorem range_residue_stalkTo_eq_of_le (hφ : 𝒳.IsSpecialFibreMap η OY φ)
    (hη : Flat η.left ∧ Mono η.left) {x : 𝒳.sch.left} (hx : φ (closedPoint OY.1) ⤳ x)
    {V : ValuationSubring (ResidueField OY.1)} (hV : V ≠ ⊤)
    (hle : ((residue OY.1).comp (Scheme.stalkTo φ hx).hom).range ≤ V.toSubring) :
    ((residue OY.1).comp (Scheme.stalkTo φ hx).hom).range = V.toSubring :=
  SpecialFibre.range_residue_stalkTo_eq_of_le 𝒳.sch.hom φ (comp_hom_of_extends hφ.1) hφ.2.1
    (trdeg_residueField_overInt_le_one hη OY) hφ.bijective_stalkClosedPointTo.2 hx hV hle

/-- **A valuation ring over `𝒪_{ℂ_p}` with centre `ξ` on `𝒳` is `O_Y`**: it dominates the valuation
ring `𝒪_{𝒳,ξ} = O_Y`. -/
theorem eq_of_apply_closedPoint_eq (hφ : 𝒳.IsSpecialFibreMap η OY φ) {W : OverInt p F}
    {l : Spec (.of W.1) ⟶ 𝒳.sch.left}
    (hl : Spec.map (CommRingCat.ofHom (algebraMap W.1 F)) ≫ l = 𝒳.genericPoint η)
    (h : l (closedPoint W.1) = φ (closedPoint OY.1)) : W = OY := by
  let b := Scheme.stalkTo l (specializes_of_eq h)
  have hb : IsLocalHom b.hom := Scheme.isLocalHom_stalkTo l h
  -- `𝒪_{𝒳,ξ} → O_Y ⊂ F` and `b : 𝒪_{𝒳,ξ} → W ⊂ F` agree
  have key (g : OY.1) :
      ∃ t, (Scheme.stalkClosedPointTo φ).hom t = g ∧ ((b.hom t : W.1) : F) = g := by
    obtain ⟨t, rfl⟩ := hφ.bijective_stalkClosedPointTo.2 g
    have e := Scheme.stalkTo_comp_eq_of_comp_eq (hl.trans hφ.1.symm) (specializes_of_eq h)
      specializes_rfl
    rw [Scheme.stalkTo_rfl] at e
    exact ⟨t, rfl, congrArg (fun g => g.hom t) e⟩
  have hle : OY.1.toSubring ≤ W.1.toSubring := fun g hg => by
    obtain ⟨t, -, ht⟩ := key ⟨g, hg⟩
    have h1 : ((b.hom t : W.1) : F) = g := ht
    exact h1 ▸ (b.hom t).2
  have hdom : OY.1.toLocalSubring ≤ W.1.toLocalSubring := by
    refine ⟨hle, ⟨fun g hg => ?_⟩⟩
    obtain ⟨t, rfl, ht⟩ := key g
    have hg' : IsUnit (b.hom t) := (Subtype.ext ht : b.hom t = Subring.inclusion hle _) ▸ hg
    exact (isUnit_of_map_unit b.hom t hg').map _
  exact Subtype.ext (ValuationSubring.toLocalSubring_injective
    ((ValuationSubring.isMax_toLocalSubring OY.1).eq_of_le hdom).symm)

end IsSpecialFibreMap

end SpecialFibre

end SmoothProjCurve.GoodModel

open SmoothProjCurve.GoodModel

/-! ### The parts of `exists_modelDisks`

Throughout, `φ : Spec O_Y → 𝒳` is the map of `IsSpecialFibreValuation` (`IsSpecialFibreMap`), and
`ξ` is the image of the closed point, the generic point of the special fibre `𝒳_s`. The points `x`
with `ξ ⤳ x` are the points of `𝒳_s`. -/

section Parts

variable {F : Type} [Field F] [Algebra ℂ_[p] F] (OY : OverInt p F)
  (X : SmoothProjCurve ℂ_[p]) (𝒳 : X.GoodModel (PadicComplexInt p))
  (η : SAV.spec ℂ_[p] F ⟶ X.toOver) (hη : Flat η.left ∧ Mono η.left)
  (φ : Spec (.of OY.1) ⟶ 𝒳.sch.left) (hφ : 𝒳.IsSpecialFibreMap η OY φ)

include hη hφ

/-- **(a) Every place of `F_0` has a centre on the special fibre** (part of `exists_modelDisks`;
draft §3, `metrodisks.tex` l.62–80). For every place `P` of `F_0`, there is a closed point `x` of
`𝒳_s` at which `P` is centred (`IsCentre`).

Proof. By `hφ`, the special fibre `𝒳_s` is integral with generic point `ξ`, and its function field
`κ(ξ)` is the residue field `F_0` of `O_Y = 𝒪_{𝒳,ξ}`. `𝒳_s` is proper over `κ`, so the valuation
ring `𝒪_P ⊂ F_0` has a centre `x` on `𝒳_s` (valuative criterion of properness: Hartshorne,
*Algebraic Geometry*, II.4.7; Stacks 0BX5): `Spec 𝒪_P → 𝒳_s` extends the generic point, maps the
closed point to `x`, and `𝒪_{𝒳_s,x} → 𝒪_P` is local. As `𝒪_P ≠ F_0`, `x ≠ ξ`, so `x` is closed,
since `𝒳_s` is a curve. The residue in `F_0` of `g ∈ 𝒪_{𝒳,x}` is the image of `g` under
`𝒪_{𝒳,x} → 𝒪_{𝒳_s,x} ⊂ 𝒪_P`. -/
theorem exists_isCentre (hF0 : TauCeti.IsFunctionField (κ p) (ResidueField OY.1))
    (P : TauCeti.Place (κ p) (ResidueField OY.1)) :
    ∃ x : 𝒳.sch.left, φ.base (IsLocalRing.closedPoint OY.1) ⤳ x ∧
      IsClosed ({x} : Set 𝒳.sch.left) ∧ IsCentre φ x P := by
  have _ := hF0 -- not needed: the place `P` is given
  -- the valuative criterion, for `Spec F_0 → Spec O_Y → 𝒳` and `c : 𝒪_{ℂ_p} → κ → 𝒪_P`
  let c : PadicComplexInt p →+* P.integers :=
    (algebraMap (κ p) P.integers).comp (residue (PadicComplexInt p))
  have hκ : IsLocalHom (algebraMap (κ p) P.integers) :=
    ⟨fun a ha => isUnit_iff_ne_zero.mpr fun h => by simp [h] at ha⟩
  have hc : IsLocalHom (CommRingCat.ofHom c).hom := RingHom.isLocalHom_comp _ _
  have hsq : (Spec.map (CommRingCat.ofHom (residue OY.1)) ≫ φ) ≫ 𝒳.sch.hom =
      Spec.map (CommRingCat.ofHom (algebraMap P.integers (ResidueField OY.1))) ≫
        Spec.map (CommRingCat.ofHom c) := by
    rw [Category.assoc, comp_hom_of_extends hφ.1, ← Spec.map_comp, ← Spec.map_comp]
    rfl
  have hex : ValuativeCriterion.Existence 𝒳.sch.hom :=
    (UniversallyClosed.eq_valuativeCriterion ▸ (inferInstance : UniversallyClosed 𝒳.sch.hom)).1
  obtain ⟨⟨l, hl, hl'⟩⟩ := (hex
    { R := P.integers
      K := ResidueField OY.1
      i₁ := Spec.map (CommRingCat.ofHom (residue OY.1)) ≫ φ
      i₂ := Spec.map (CommRingCat.ofHom c)
      commSq := ⟨hsq⟩ }).exists_lift
  let x := l (closedPoint P.integers)
  have hx : φ (closedPoint OY.1) ⤳ x := hφ.2.1 x
    ((congrArg (fun g => g (closedPoint P.integers)) hl').trans Spec_closedPoint)
  -- the residues of the elements of `𝒪_{𝒳,x}` lie in `𝒪_P`
  have hres (t) : residue OY.1 ((Scheme.stalkTo φ hx).hom t) ∈ P.integers := by
    have h : ((Scheme.stalkTo l specializes_rfl).hom t : ResidueField OY.1) =
        residue OY.1 ((Scheme.stalkTo φ hx).hom t) :=
      congrArg (fun g => g.hom t) (Scheme.stalkTo_comp_eq_of_comp_eq hl specializes_rfl hx)
    exact h ▸ ((Scheme.stalkTo l specializes_rfl).hom t).2
  refine ⟨x, hx, hφ.isClosed_singleton hη hx fun h => ?_, fun g hg => ?_⟩
  · -- `x ≠ ξ`: the residues of the elements of `𝒪_{𝒳,ξ} = O_Y` are all of `F_0 ≠ 𝒪_P`
    refine P.integers_ne_top (top_le_iff.mp fun e _ => ?_)
    obtain ⟨r, rfl⟩ := residue_surjective e
    obtain ⟨t, rfl⟩ := hφ.bijective_stalkClosedPointTo.2 r
    have h1 := Scheme.stalkSpecializes_stalkTo φ hx (specializes_of_eq h)
    rw [Scheme.stalkTo_rfl] at h1
    exact (congrArg (fun g => residue OY.1 (g.hom t)) h1) ▸ hres _
  · obtain ⟨t, rfl⟩ := (mem_localSubring_iff hx).mp hg
    exact P.mem_integers_iff_ord_nonneg.mp (hres t)

/-- **(a′) A point of the special fibre is the centre of at most one place** (part of
`exists_modelDisks`; draft §3, `metrodisks.tex` l.62–80).

Proof. The residues in `F_0` of the elements of `𝒪_{𝒳,x}` form the local ring `𝒪_{𝒳_s,x}`, the
image of `𝒪_{𝒳,x} → 𝒪_{𝒳_s,x} → κ(ξ) = F_0` (the first map is onto, as `𝒳_s → 𝒳` is a closed
immersion). For `x = ξ` this is `F_0`, and no place is centred at `ξ`. Otherwise `x` is a closed
point of the smooth curve `𝒳_s` over `κ`, so `𝒪_{𝒳_s,x}` is a discrete valuation ring with
fraction field `F_0`. A valuation ring of `F_0` other than `F_0` that contains it is equal to it.
So `𝒪_P = 𝒪_Q`, and the normalized valuations of `P` and `Q` agree. -/
theorem eq_of_isCentre (x : 𝒳.sch.left) (hx : φ.base (IsLocalRing.closedPoint OY.1) ⤳ x)
    (P Q : TauCeti.Place (κ p) (ResidueField OY.1)) (hP : IsCentre φ x P)
    (hQ : IsCentre φ x Q) : P = Q := by
  -- `𝒪_P` consists of the residues of the elements of `𝒪_{𝒳,x}`
  have key (P : TauCeti.Place (κ p) (ResidueField OY.1)) (hP : IsCentre φ x P) :
      ((residue OY.1).comp (Scheme.stalkTo φ hx).hom).range = P.integers.toSubring := by
    refine hφ.range_residue_stalkTo_eq_of_le hη hx P.integers_ne_top ?_
    rintro _ ⟨t, rfl⟩
    exact P.mem_integers_iff_ord_nonneg.mpr (hP _ ((mem_localSubring_iff hx).mpr ⟨t, rfl⟩))
  exact TauCeti.Place.integers_injective
    (ValuationSubring.toSubring_injective ((key P hP).symm.trans (key Q hQ)))

/-! ### The parts of `exists_standardEtaleChart`

The chart at `x` is an open immersion `j : Spec S → 𝒳` over `Spec 𝒪_{ℂ_p}` whose image contains
`x`, with `S` standard étale over `𝒪_{ℂ_p}[t_1, …, t_n]`. A point `y` of `Spec S` is a prime
`y.asIdeal` of `S`. -/

omit hη hφ in
open OAI.ArithmeticGeometry.Models.SpreadingOut.SmoothGeometricIntegrality.Construction in
/-- **`𝒳` is integral** (step of `exists_standardEtaleChart`). `𝒳` is smooth over the domain
`𝒪_{ℂ_p}`, hence flat, and its generic fibre `X` is integral (`X` is geometrically integral).
So `X` is schematically dense in `𝒳`, and `𝒳` is integral: openai/math's
`smooth_model_integral_of_integral_generic`, used in the same way in chrisflav's #1072. -/
theorem isIntegral_sch : IsIntegral 𝒳.sch.left := by
  let O := PadicComplexInt p
  have : IsIso 𝒳.generic.hom.left := inferInstanceAs (IsIso ((Over.forget _).map 𝒳.generic.hom))
  have : IsIso 𝒳.generic.inv.left := inferInstanceAs (IsIso ((Over.forget _).map 𝒳.generic.inv))
  have : IsIntegral X.toOver.left := GeometricallyIntegral.isIntegral_of_subsingleton X.toOver.hom
  have : Nonempty ((genericFibre O).obj 𝒳.sch).left :=
    ⟨𝒳.generic.inv.left (Classical.arbitrary _)⟩
  have : IsIntegral ((genericFibre O).obj 𝒳.sch).left :=
    isIntegral_of_isOpenImmersion 𝒳.generic.hom.left
  exact smooth_model_integral_of_integral_generic (algebraMap O ℂ_[p]) Subtype.val_injective 𝒳.sch

omit hη hφ in
/-- **The ring of a nonempty open affine of `𝒳` is a domain**, since `𝒳` is integral
(`isIntegral_sch`). -/
theorem isDomain_of_isOpenImmersion {S : Type} [CommRing S] (j : Spec (.of S) ⟶ 𝒳.sch.left)
    [IsOpenImmersion j] [Nonempty (Spec (.of S))] : IsDomain S := by
  have := isIntegral_sch p X 𝒳
  have := isIntegral_of_isOpenImmersion j
  exact (affine_isIntegral_iff (.of S)).mp this

omit hη hφ in
/-- **Smooth schemes are étale-locally affine spaces** (step of `exists_standardEtaleChart`).
Every point `x` of `𝒳` has an affine open neighbourhood `Spec S` over `Spec 𝒪_{ℂ_p}` with `S`
standard étale over `𝒪_{ℂ_p}[t_1, …, t_n]` for some `n`.

Proof. `𝒳 → Spec 𝒪_{ℂ_p}` is smooth, so `x` has an affine open neighbourhood `Spec A` with `A`
smooth over `𝒪_{ℂ_p}` (`AlgebraicGeometry.Smooth.exists_isStandardSmooth`). By
`Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial` at the prime `𝔭_x` of `A`, there is
`f ∉ 𝔭_x` with `S = A_f` standard étale over `𝒪_{ℂ_p}[t_1, …, t_n]`, and `Spec A_f` is the
basic open `D(f) ∋ x` of `Spec A`. -/
theorem exists_openImmersion_isStandardEtale (x : 𝒳.sch.left) :
    ∃ (S : Type) (_ : CommRing S) (_ : Algebra (PadicComplexInt p) S)
      (j : Spec (.of S) ⟶ 𝒳.sch.left) (_ : IsOpenImmersion j) (n : ℕ)
      (_ : Algebra (MvPolynomial (Fin n) (PadicComplexInt p)) S)
      (_ : IsScalarTower (PadicComplexInt p) (MvPolynomial (Fin n) (PadicComplexInt p)) S)
      (_ : Algebra.IsStandardEtale (MvPolynomial (Fin n) (PadicComplexInt p)) S),
      j ≫ 𝒳.sch.hom = Spec.map (CommRingCat.ofHom (algebraMap (PadicComplexInt p) S)) ∧
      x ∈ Set.range j.base := by
  classical
  obtain ⟨A, i, _, ⟨q, hq⟩, -⟩ :=
    𝒳.sch.left.exists_affine_mem_range_and_range_subset (x := x) (U := ⊤) (by simp)
  let α := Spec.preimage (i ≫ 𝒳.sch.hom)
  let : Algebra (PadicComplexInt p) A := α.hom.toAlgebra
  have hα : Spec.map α = i ≫ 𝒳.sch.hom := Spec.map_preimage _
  have hs : Smooth (Spec.map α) := by
    rw [hα]
    infer_instance
  have : Algebra.Smooth (PadicComplexInt p) A :=
    (HasRingHomProperty.Spec_iff (P := @Smooth) (φ := α)).mp hs
  have : q.asIdeal.IsPrime := q.2
  have : Algebra.IsSmoothAt (PadicComplexInt p) q.asIdeal := by
    change q ∈ Algebra.smoothLocus (PadicComplexInt p) A
    rw [Algebra.smoothLocus_eq_univ]
    trivial
  obtain ⟨f, hf, n, _, hTower, hEtale⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := PadicComplexInt p)
      (p := q.asIdeal)
  let S := Localization.Away f
  let i' : Spec (.of S) ⟶ Spec A :=
    Spec.map (CommRingCat.ofHom (algebraMap A S))
  refine ⟨S, inferInstance, inferInstance, i' ≫ i, inferInstance, n, _, hTower, hEtale, ?_, ?_⟩
  · rw [Category.assoc, ← hα, ← Spec.map_comp]
    congr 1
  · obtain ⟨y, hy⟩ :=
      (PrimeSpectrum.localization_away_comap_range S f).ge
        (show q ∈ PrimeSpectrum.basicOpen f from hf)
    exact ⟨y, (congrArg i.base hy).trans hq⟩

open CategoryTheory.Limits in
omit hη hφ in
/-- **The relative dimension is `1`** (step of `exists_standardEtaleChart`). If a nonempty open
affine `Spec S` of `𝒳` over `Spec 𝒪_{ℂ_p}` is standard étale over `𝒪_{ℂ_p}[t_1, …, t_n]`, then
`n = 1`.

Proof. The relative dimension of the smooth model is locally constant, hence constant by
integrality. On the generic fibre it is one by base change. Both the open immersion of the
chart and its coordinate map are étale, so the relative dimension on the chart is also
that of affine space, namely `n`. -/
theorem eq_one_of_isStandardEtale {S : Type} [CommRing S] [Algebra (PadicComplexInt p) S]
    (j : Spec (.of S) ⟶ 𝒳.sch.left) [IsOpenImmersion j]
    (hj : j ≫ 𝒳.sch.hom = Spec.map (CommRingCat.ofHom (algebraMap (PadicComplexInt p) S)))
    [Nonempty (Spec (.of S))] {n : ℕ} [Algebra (MvPolynomial (Fin n) (PadicComplexInt p)) S]
    [IsScalarTower (PadicComplexInt p) (MvPolynomial (Fin n) (PadicComplexInt p)) S]
    [Algebra.IsStandardEtale (MvPolynomial (Fin n) (PadicComplexInt p)) S] : n = 1 := by
  let O := PadicComplexInt p
  let P := MvPolynomial (Fin n) O
  let a := Spec.map (CommRingCat.ofHom (algebraMap P S))
  let b := Spec.map (CommRingCat.ofHom (algebraMap O P))
  have : Etale a := (HasRingHomProperty.Spec_iff (P := @Etale)).2
    (RingHom.etale_algebraMap.mpr inferInstance)
  have : SmoothOfRelativeDimension n b := by
    apply (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension n)).mpr
    apply RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso
    change RingHom.IsStandardSmoothOfRelativeDimension n (algebraMap O P)
    rw [RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
    infer_instance
  have : Smooth b := SmoothOfRelativeDimension.smooth n b
  have hb (y : Spec (.of P)) : b.rdim y = n :=
    (Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mp ‹SmoothOfRelativeDimension n b›).2 y
  have hab : a ≫ b = j ≫ 𝒳.sch.hom := by
    change Spec.map (CommRingCat.ofHom (algebraMap P S)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap O P)) = _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq O P S, hj]
  let x : Spec (.of S) := Classical.arbitrary _
  have hchart : (j ≫ 𝒳.sch.hom).rdim x = n := by
    rw [← hab, Scheme.Hom.rdim_comp a b x, Scheme.Hom.rdim_of_etale a x, zero_add, hb]
  have : IsIntegral 𝒳.sch.left := isIntegral_sch p X 𝒳
  have : IsIntegral X.toOver.left := GeometricallyIntegral.isIntegral_of_subsingleton X.toOver.hom
  let ι := Spec.map (CommRingCat.ofHom (algebraMap O ℂ_[p]))
  let i := 𝒳.generic.inv.left ≫ pullback.fst 𝒳.sch.hom ι
  have hpb : IsPullback i X.toOver.hom 𝒳.sch.hom ι := by
    have : IsIso 𝒳.generic.inv.left := inferInstanceAs (IsIso ((Over.forget _).map 𝒳.generic.inv))
    have hs : IsPullback 𝒳.generic.inv.left X.toOver.hom
        (pullback.snd 𝒳.sch.hom ι) (𝟙 _) :=
      IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id]; exact Over.w 𝒳.generic.inv⟩
    simpa only [Category.id_comp] using hs.paste_horiz (IsPullback.of_hasPullback 𝒳.sch.hom ι)
  let y : X.toOver.left := Classical.arbitrary _
  have hy : X.toOver.hom.rdim y = 1 := by
    exact_mod_cast (X.toOver.hom.rdim_eq_dim y).trans X.dim_eq_one
  have hmod : 𝒳.sch.hom.rdim (i y) = 1 := (Scheme.Hom.rdim_baseChange hpb y).symm.trans hy
  have hjx : 𝒳.sch.hom.rdim (j x) = 1 :=
    (𝒳.sch.hom.isLocallyConstant_rdim.apply_eq_of_preconnectedSpace _ _).trans hmod
  rw [Scheme.Hom.rdim_comp j 𝒳.sch.hom x, Scheme.Hom.rdim_of_etale j x, zero_add, hjx] at hchart
  exact hchart.symm

omit hη hφ in
/-- **`κ(x) = κ` at a closed point of `𝒳`** (step of `exists_standardEtaleChart`; the
Nullstellensatz). Let `Spec S` be an open affine of `𝒳` over `Spec 𝒪_{ℂ_p}`, with `S` of finite
type over `𝒪_{ℂ_p}`, and `y ∈ Spec S` over a closed point `x` of `𝒳`. Then there is a
homomorphism `ψ : S → κ` over `𝒪_{ℂ_p}` with kernel `y`.

Proof. `x` is closed in `𝒳` and `j` is injective, so `y` is closed in `Spec S`: `y` is a maximal
ideal. `𝒳 → Spec 𝒪_{ℂ_p}` is proper, hence closed, so `x` lies over the closed point of
`Spec 𝒪_{ℂ_p}`: `𝔪 S ⊆ y`. So `S/y` is a field of finite type over the algebraically closed field
`κ = 𝒪_{ℂ_p}/𝔪`, and `κ → S/y` is an isomorphism (Zariski's lemma). `ψ` is `S → S/y ≅ κ`. -/
theorem exists_algHom_of_isClosed {S : Type} [CommRing S] [Algebra (PadicComplexInt p) S]
    [Algebra.FiniteType (PadicComplexInt p) S] (j : Spec (.of S) ⟶ 𝒳.sch.left)
    [IsOpenImmersion j]
    (hj : j ≫ 𝒳.sch.hom = Spec.map (CommRingCat.ofHom (algebraMap (PadicComplexInt p) S)))
    (x : 𝒳.sch.left) (hxc : IsClosed ({x} : Set 𝒳.sch.left)) (y : Spec (.of S))
    (hy : j.base y = x) :
    ∃ ψ : S →ₐ[PadicComplexInt p] κ p, ∀ s, ψ s = 0 ↔ s ∈ y.asIdeal := by
  classical
  -- `y` is a maximal ideal
  have hyc : IsClosed ({y} : Set (Spec (.of S))) := by
    have : ({y} : Set (Spec (.of S))) = j.base ⁻¹' {x} := by
      ext z
      simp only [Set.mem_singleton_iff, Set.mem_preimage]
      exact ⟨fun h ↦ h ▸ hy, fun h ↦ j.isOpenEmbedding.injective (h.trans hy.symm)⟩
    rw [this]
    exact hxc.preimage j.base.hom.continuous
  have hmax : y.asIdeal.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal y).mp hyc
  -- `x` lies over the closed point of `Spec 𝒪_{ℂ_p}`, since `𝒳` is proper
  have hcl : 𝒳.sch.hom.base x = IsLocalRing.closedPoint (PadicComplexInt p) := by
    have h1 : IsClosed ({𝒳.sch.hom.base x} : Set (Spec (.of (PadicComplexInt p)))) := by
      simpa using 𝒳.sch.hom.isClosedMap _ hxc
    have := (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mp h1
    exact PrimeSpectrum.ext (IsLocalRing.eq_maximalIdeal this)
  have hcomap : maximalIdeal (PadicComplexInt p) ≤
      y.asIdeal.comap (algebraMap (PadicComplexInt p) S) := by
    have h2 : 𝒳.sch.hom.base (j.base y) =
        PrimeSpectrum.comap (algebraMap (PadicComplexInt p) S) y :=
      congrArg (fun f ↦ f.base y) hj
    rw [hy, hcl] at h2
    exact (congrArg PrimeSpectrum.asIdeal h2).le
  -- `S/y` is a finite extension of `κ`, hence `κ`
  let _ : Field (S ⧸ y.asIdeal) := Ideal.Quotient.field _
  let f : κ p →+* S ⧸ y.asIdeal := Ideal.Quotient.lift (maximalIdeal (PadicComplexInt p))
    ((Ideal.Quotient.mk y.asIdeal).comp (algebraMap (PadicComplexInt p) S)) fun a ha ↦
      Ideal.Quotient.eq_zero_iff_mem.mpr (hcomap ha)
  let _ : Algebra (κ p) (S ⧸ y.asIdeal) := f.toAlgebra
  have hf : ∀ a : PadicComplexInt p, algebraMap (κ p) (S ⧸ y.asIdeal) (residue _ a) =
      Ideal.Quotient.mk y.asIdeal (algebraMap (PadicComplexInt p) S a) := fun a ↦
    Ideal.Quotient.lift_mk _ _ _
  have : IsScalarTower (PadicComplexInt p) (κ p) (S ⧸ y.asIdeal) :=
    IsScalarTower.of_algebraMap_eq fun a ↦ (hf a).symm
  have : Algebra.FiniteType (PadicComplexInt p) (S ⧸ y.asIdeal) :=
    Algebra.FiniteType.trans (S := S) inferInstance inferInstance
  have : Algebra.FiniteType (κ p) (S ⧸ y.asIdeal) :=
    Algebra.FiniteType.of_restrictScalars_finiteType (PadicComplexInt p) (κ p) _
  have : Module.Finite (κ p) (S ⧸ y.asIdeal) :=
    finite_of_finite_type_of_isJacobsonRing (κ p) (S ⧸ y.asIdeal)
  have hbij : Function.Bijective (algebraMap (κ p) (S ⧸ y.asIdeal)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  let e : κ p ≃ₐ[κ p] S ⧸ y.asIdeal := AlgEquiv.ofBijective (Algebra.ofId (κ p) _) hbij
  have hcomm : ∀ a : PadicComplexInt p, e.symm (Ideal.Quotient.mk y.asIdeal
      (algebraMap (PadicComplexInt p) S a)) = algebraMap (PadicComplexInt p) (κ p) a := by
    intro a
    rw [AlgEquiv.symm_apply_eq, IsLocalRing.ResidueField.algebraMap_eq]
    exact (hf a).symm
  refine ⟨{ toRingHom := e.symm.toRingEquiv.toRingHom.comp (Ideal.Quotient.mk y.asIdeal)
            commutes' := hcomm }, fun s ↦ ?_⟩
  change e.symm (Ideal.Quotient.mk y.asIdeal s) = 0 ↔ s ∈ y.asIdeal
  rw [map_eq_zero_iff _ e.symm.injective, Ideal.Quotient.eq_zero_iff_mem]

omit hη in
/-- **`𝔪S` is the prime of `ξ`** (step of `exists_standardEtaleChart`). Let `Spec S` be an open
affine of `𝒳` over `Spec 𝒪_{ℂ_p}` with `S` smooth over `𝒪_{ℂ_p}`, and `ζ ∈ Spec S` the point
over the generic point `ξ` of `𝒳_s`. Then `ζ = 𝔪 S`, for `𝔪` the maximal ideal of `𝒪_{ℂ_p}`.

Proof. `ξ` lies over the closed point of `Spec 𝒪_{ℂ_p}` (`comp_hom_of_extends`), so
`𝔪S ⊆ ζ`. A prime `J ⊇ 𝔪S` of `S` is a point of `Spec S` over a point of `𝒳_s`, which is a
specialization of `ξ` (`hφ`); as `j` is an embedding, `ζ ⊆ J`. So `ζ ⊆ √(𝔪S)`. Finally
`S/𝔪S ≅ S ⊗ κ` is smooth over `κ`, hence reduced (openai/math's `isReduced_of_smooth`), so
`√(𝔪S) = 𝔪S`. -/
theorem asIdeal_eq_map_maximalIdeal {S : Type} [CommRing S] [Algebra (PadicComplexInt p) S]
    [Algebra.Smooth (PadicComplexInt p) S] (j : Spec (.of S) ⟶ 𝒳.sch.left) [IsOpenImmersion j]
    (hj : j ≫ 𝒳.sch.hom = Spec.map (CommRingCat.ofHom (algebraMap (PadicComplexInt p) S)))
    (ζ : Spec (.of S)) (hζ : j.base ζ = φ.base (IsLocalRing.closedPoint OY.1)) :
    ζ.asIdeal = (maximalIdeal (PadicComplexInt p)).map (algebraMap _ S) := by
  -- the image in `Spec 𝒪_{ℂ_p}` of a point of `Spec S`
  have himg : ∀ z : Spec (.of S), 𝒳.sch.hom.base (j.base z) =
      PrimeSpectrum.comap (algebraMap (PadicComplexInt p) S) z :=
    fun z ↦ congrArg (fun f ↦ f.base z) hj
  -- `𝔪S ⊆ ζ`
  have hle : (maximalIdeal (PadicComplexInt p)).map (algebraMap _ S) ≤ ζ.asIdeal := by
    rw [Ideal.map_le_iff_le_comap]
    have h1 : 𝒳.sch.hom.base (φ.base (IsLocalRing.closedPoint OY.1)) =
        IsLocalRing.closedPoint (PadicComplexInt p) := by
      have h := congrArg (fun f ↦ f.base (IsLocalRing.closedPoint OY.1))
        (comp_hom_of_extends hφ.1)
      refine h.trans ?_
      have := (OAI.NumberTheory.Transcendence.RZ.local_iff (algebraMap ℂ_[p] F)
        (integralMap OY.2) (fun _ ↦ rfl)).mpr OY.2
      exact (isLocalHom_iff_comap_closedPoint (integralMap OY.2)).mp this
    rw [← hζ, himg] at h1
    exact (congrArg PrimeSpectrum.asIdeal h1).ge
  -- `ζ ⊆ √(𝔪S)`
  have hrad : ζ.asIdeal ≤ ((maximalIdeal (PadicComplexInt p)).map (algebraMap _ S)).radical := by
    rw [Ideal.radical_eq_sInf]
    refine le_sInf fun J ⟨hIJ, hJ⟩ ↦ ?_
    let z : Spec (.of S) := ⟨J, hJ⟩
    have hz : 𝒳.sch.hom.base (j.base z) = IsLocalRing.closedPoint (PadicComplexInt p) := by
      rw [himg]
      refine PrimeSpectrum.ext ?_
      change J.comap _ = maximalIdeal _
      exact ((IsLocalRing.maximalIdeal.isMaximal _).eq_of_le (Ideal.comap_ne_top _ hJ.ne_top)
        (Ideal.map_le_iff_le_comap.mp hIJ)).symm
    have hsp := hφ.2.1 _ hz
    rw [← hζ, j.isOpenEmbedding.isInducing.specializes_iff] at hsp
    exact (PrimeSpectrum.le_iff_specializes ζ z).mpr hsp
  -- `S/𝔪S` is reduced
  have hred : ((maximalIdeal (PadicComplexInt p)).map (algebraMap _ S)).IsRadical := by
    rw [Ideal.isRadical_iff_quotient_reduced]
    let k := PadicComplexInt p ⧸ maximalIdeal (PadicComplexInt p)
    have : IsReduced (TensorProduct (PadicComplexInt p) k S) :=
      OAI.NumberTheory.Transcendence.isReduced_of_smooth k (TensorProduct (PadicComplexInt p) k S)
    let e := (Algebra.TensorProduct.quotIdealMapEquivTensorQuot S
      (maximalIdeal (PadicComplexInt p))).toRingEquiv.trans
        (Algebra.TensorProduct.comm (PadicComplexInt p) S k).toRingEquiv
    exact isReduced_of_injective e.toRingHom e.injective
  exact le_antisymm (hrad.trans hred) hle

set_option linter.unusedSectionVars false in
/-- **The local rings are localizations of `S`** (step of `exists_standardEtaleChart`). Let
`Spec S` be an open affine of `𝒳` over `Spec 𝒪_{ℂ_p}`, with `S` a domain, containing the point
`ζ` over `ξ` and the point `y` over a point `x` of `𝒳_s`. There is an injective map `ι : S → F`
over `𝒪_{ℂ_p}` such that `𝒪_{𝒳,x}` (`localSubring`) is the localization of `S` at `y` and `O_Y`
is the localization at `ζ`, as subrings of `F`.

Proof. The stalks of `Spec S` are the localizations `S_y`, and `j` induces isomorphisms on stalks.
`ι` is `S → S_ζ ≅ 𝒪_{𝒳,ξ} ≅ O_Y ⊂ F`, the middle isomorphism by `hφ`. It is injective, since `S`
is a domain. The specialization `𝒪_{𝒳,x} → 𝒪_{𝒳,ξ}` is the localization map `S_y → S_ζ`, so
`localSubring φ x` is the image of `S_y`. `ι` is over `𝒪_{ℂ_p}` by `hj` and the first property of
`hφ`: `Spec F → Spec O_Y → 𝒳` is the generic point, which lies over `Spec ℂ_p → Spec 𝒪_{ℂ_p}`. -/
theorem exists_ringHom_eq_localization {S : Type} [CommRing S] [IsDomain S]
    [Algebra (PadicComplexInt p) S] (j : Spec (.of S) ⟶ 𝒳.sch.left) [IsOpenImmersion j]
    (hj : j ≫ 𝒳.sch.hom = Spec.map (CommRingCat.ofHom (algebraMap (PadicComplexInt p) S)))
    (x : 𝒳.sch.left) (hx : φ.base (IsLocalRing.closedPoint OY.1) ⤳ x)
    (y : Spec (.of S)) (hy : j.base y = x)
    (ζ : Spec (.of S)) (hζ : j.base ζ = φ.base (IsLocalRing.closedPoint OY.1)) :
    ∃ ι : S →+* F, Function.Injective ι ∧
      (∀ a : PadicComplexInt p, ι (algebraMap _ S a) = algebraMap ℂ_[p] F a) ∧
      (localSubring φ x : Set F) = {g | ∃ a s : S, s ∉ y.asIdeal ∧ g * ι s = ι a} ∧
      (OY.1 : Set F) = {g | ∃ a s : S, s ∉ ζ.asIdeal ∧ g * ι s = ι a} := by
  subst x
  let B := Spec (.of S)
  let ξ := φ (closedPoint OY.1)
  let u (z : B) (hz : ξ ⤳ j z) : B.presheaf.stalk z ⟶ CommRingCat.of OY.1 :=
    inv (j.stalkMap z) ≫ Scheme.stalkTo φ hz
  let a (z : B) (hz : ξ ⤳ j z) : CommRingCat.of S ⟶ CommRingCat.of OY.1 :=
    StructureSheaf.toStalk S z ≫ u z hz
  have ha (z : B) (hz : ξ ⤳ j z) : Spec.map (a z hz) ≫ j = φ := by
    calc
      Spec.map (a z hz) ≫ j = Spec.map (u z hz) ≫ (B.fromSpecStalk z ≫ j) := by
        rw [Spec.fromSpecStalk_eq' (CommRingCat.of S) z]
        exact Spec.map_comp_assoc (StructureSheaf.toStalk S z) (u z hz) j
      _ = Spec.map (Scheme.stalkTo φ hz) ≫ 𝒳.sch.left.fromSpecStalk (j z) := by
        rw [← Scheme.SpecMap_stalkMap_fromSpecStalk j]
        change Spec.map (inv (j.stalkMap z) ≫ Scheme.stalkTo φ hz) ≫ _ = _
        rw [Spec.map_comp_assoc, ← Spec.map_comp_assoc (j.stalkMap z) (inv (j.stalkMap z)),
          IsIso.hom_inv_id, Spec.map_id, Category.id_comp]
      _ = φ := Scheme.specMap_stalkTo φ hz
  let hzζ : ξ ⤳ j ζ := specializes_of_eq hζ.symm
  let α := a ζ hzζ
  let ι : S →+* F := OY.1.subtype.comp α.hom
  have he : IsIso (u ζ hzζ) := by
    have := hφ.2.2
    have : IsIso (Scheme.stalkClosedPointTo φ) := by
      unfold Scheme.stalkClosedPointTo
      infer_instance
    change IsIso (inv (j.stalkMap ζ) ≫
      (𝒳.sch.left.presheaf.stalkCongr (Inseparable.of_eq hζ)).hom ≫ Scheme.stalkClosedPointTo φ)
    infer_instance
  have huζ : Function.Bijective (u ζ hzζ).hom := ConcreteCategory.bijective_of_isIso _
  have hgζ : Function.Injective (StructureSheaf.toStalk S ζ).hom := by
    have : ζ.asIdeal.IsPrime := ζ.2
    let : Algebra S (B.presheaf.stalk ζ) := StructureSheaf.stalkAlgebra S ζ
    have : IsLocalization.AtPrime (B.presheaf.stalk ζ) ζ.asIdeal :=
      StructureSheaf.IsLocalization.to_stalk S ζ
    change Function.Injective (algebraMap S (B.presheaf.stalk ζ))
    apply IsLocalization.injective _ (M := ζ.asIdeal.primeCompl)
    apply le_nonZeroDivisors_of_noZeroDivisors
    exact fun h0 ↦ h0 (Ideal.zero_mem _)
  have hι : Function.Injective ι := Subtype.val_injective.comp (huζ.1.comp hgζ)
  have hbase : CommRingCat.ofHom (algebraMap (PadicComplexInt p) S) ≫ α =
      CommRingCat.ofHom (integralMap OY.2) := Spec.map_injective (by
    rw [Spec.map_comp, ← hj, ← Category.assoc, ha, comp_hom_of_extends hφ.1])
  have hf (z : B) (hz : ξ ⤳ j z) : a z hz = α :=
    Spec.map_injective ((cancel_mono j).mp ((ha z hz).trans (ha ζ hzζ).symm))
  have hfrac (z : B) (hz : ξ ⤳ j z) (g : F) :
      (∃ t : B.presheaf.stalk z, ((u z hz).hom t : F) = g) ↔
        ∃ b s : S, s ∉ z.asIdeal ∧ g * ι s = ι b := by
    have : z.asIdeal.IsPrime := z.2
    let : Algebra S (B.presheaf.stalk z) := StructureSheaf.stalkAlgebra S z
    have : IsLocalization.AtPrime (B.presheaf.stalk z) z.asIdeal :=
      StructureSheaf.IsLocalization.to_stalk S z
    let v : B.presheaf.stalk z →+* F := OY.1.subtype.comp (u z hz).hom
    have hv (r : S) : v (algebraMap S (B.presheaf.stalk z) r) = ι r :=
      congrArg (fun k : CommRingCat.of S ⟶ CommRingCat.of OY.1 ↦ (k.hom r : F)) (hf z hz)
    constructor
    · rintro ⟨t, rfl⟩
      obtain ⟨⟨b, s⟩, h⟩ := IsLocalization.surj z.asIdeal.primeCompl t
      refine ⟨b, s, s.property, ?_⟩
      change v t * ι s = ι b
      simpa only [map_mul, hv] using congrArg v h
    · rintro ⟨b, s, hs, h⟩
      let s₀ : z.asIdeal.primeCompl := ⟨s, hs⟩
      let t := IsLocalization.mk' (B.presheaf.stalk z) b s₀
      have ht : v t * ι s = ι b := by
        simpa only [map_mul, hv] using congrArg v (IsLocalization.mk'_spec _ b s₀)
      refine ⟨t, mul_right_cancel₀ ?_ (ht.trans h.symm)⟩
      intro he
      apply hs
      rw [hι (he.trans (map_zero ι).symm)]
      exact Ideal.zero_mem _
  refine ⟨ι, hι, ?_, ?_, ?_⟩
  · intro r
    exact congrArg (fun k : CommRingCat.of (PadicComplexInt p) ⟶ CommRingCat.of OY.1 ↦
      (k.hom r : F)) hbase
  · ext g
    change g ∈ localSubring φ (j y) ↔ ∃ b s : S, s ∉ y.asIdeal ∧ g * ι s = ι b
    rw [mem_localSubring_iff hx, ← hfrac y hx]
    constructor
    · rintro ⟨t, ht⟩
      obtain ⟨t', rfl⟩ := ConcreteCategory.bijective_of_isIso (inv (j.stalkMap y)) |>.2 t
      exact ⟨t', ht⟩
    · rintro ⟨t, ht⟩
      exact ⟨(inv (j.stalkMap y)).hom t, ht⟩
  · ext g
    change g ∈ OY.1 ↔ ∃ b s : S, s ∉ ζ.asIdeal ∧ g * ι s = ι b
    rw [← hfrac ζ hzζ]
    constructor
    · intro hg
      obtain ⟨t, ht⟩ := huζ.2 ⟨g, hg⟩
      exact ⟨t, congrArg Subtype.val ht⟩
    · rintro ⟨t, rfl⟩
      exact ((u ζ hzζ).hom t).property

/-- **(b1) A standard étale chart at a closed point of the special fibre** (part of
`exists_residueDisk_eq_localSubring`; draft §3, `metrodisks.tex` l.62–80). Let `x` be a closed
point of `𝒳_s`. There are an `𝒪_{ℂ_p}`-algebra `S`, standard étale over `𝒪_{ℂ_p}[t]`, an
injective map `ι : S → F` over `𝒪_{ℂ_p}` and a point `ψ : S → κ` over `𝒪_{ℂ_p}` such that:
* `𝒪_{𝒳,x}` (`localSubring`) is the localization of `S` at `ker ψ`: the `g ∈ F` with
  `g ι(s) = ι(a)` for some `a, s ∈ S` with `ψ(s) ≠ 0`;
* `O_Y = 𝒪_{𝒳,ξ}` is the localization of `S` at `𝔪S`, where `𝔪` is the maximal ideal of
  `𝒪_{ℂ_p}`.

Geometrically, `Spec S` is an affine neighbourhood of `x`, `ι` is the inclusion of its ring of
functions into the function field, `ψ` is the point `x`, and `𝔪S` is the generic point `ξ` of
the special fibre. `exists_residueDisk_of_standardEtale` (`ChartDisk.lean`) builds the residue
disk at `x` from these data.

Proof, from the parts above:
* the chart: an affine open `Spec S ∋ x`, standard étale over `𝒪_{ℂ_p}[t_1, …, t_n]`
  (`exists_openImmersion_isStandardEtale`, smoothness), with `n = 1`
  (`eq_one_of_isStandardEtale`, the generic fibre is a curve);
* `S` is a domain (`isDomain_of_isOpenImmersion`, `𝒳` is integral);
* `ξ ∈ Spec S`, as `ξ ⤳ x` and `Spec S` is open; call `ζ` and `y` the points over `ξ` and `x`;
* `ψ : S → κ` with kernel `y` (`exists_algHom_of_isClosed`, the Nullstellensatz);
* `ζ = 𝔪S` (`asIdeal_eq_map_maximalIdeal`, the special fibre of `Spec S` is reduced and
  irreducible);
* `ι : S → F`, with `𝒪_{𝒳,x} = S_y` and `O_Y = S_ζ` (`exists_ringHom_eq_localization`, stalks of
  an affine scheme). -/
theorem exists_standardEtaleChart (x : 𝒳.sch.left)
    (hx : φ.base (IsLocalRing.closedPoint OY.1) ⤳ x) (hxc : IsClosed ({x} : Set 𝒳.sch.left)) :
    ∃ (S : Type) (_ : CommRing S) (_ : Algebra (PadicComplexInt p) S)
      (_ : Algebra (MvPolynomial (Fin 1) (PadicComplexInt p)) S)
      (_ : IsScalarTower (PadicComplexInt p) (MvPolynomial (Fin 1) (PadicComplexInt p)) S)
      (_ : Algebra.IsStandardEtale (MvPolynomial (Fin 1) (PadicComplexInt p)) S)
      (ι : S →+* F) (ψ : S →ₐ[PadicComplexInt p] κ p),
      Function.Injective ι ∧
      (∀ a : PadicComplexInt p, ι (algebraMap _ S a) = algebraMap ℂ_[p] F a) ∧
      (localSubring φ x : Set F) = {g | ∃ a s : S, ψ s ≠ 0 ∧ g * ι s = ι a} ∧
      (OY.1 : Set F) = {g | ∃ a s : S,
        s ∉ (maximalIdeal (PadicComplexInt p)).map (algebraMap _ S) ∧ g * ι s = ι a} := by
  obtain ⟨S, _, _, j, _, n, _, _, _, hj, y, hy⟩ := exists_openImmersion_isStandardEtale p X 𝒳 x
  have : Nonempty (Spec (.of S)) := ⟨y⟩
  obtain rfl := eq_one_of_isStandardEtale p X 𝒳 j hj (n := n)
  have : IsDomain S := isDomain_of_isOpenImmersion p X 𝒳 j
  obtain ⟨ζ, hζ⟩ : φ.base (IsLocalRing.closedPoint OY.1) ∈ Set.range j.base :=
    hx.mem_open j.isOpenEmbedding.isOpen_range ⟨y, hy⟩
  have : Algebra.FiniteType (PadicComplexInt p) S :=
    Algebra.FiniteType.trans (S := MvPolynomial (Fin 1) (PadicComplexInt p)) inferInstance
      inferInstance
  have : Algebra.Smooth (PadicComplexInt p) S :=
    Algebra.Smooth.comp _ (MvPolynomial (Fin 1) (PadicComplexInt p)) S
  obtain ⟨ψ, hψ⟩ := exists_algHom_of_isClosed p X 𝒳 j hj x hxc y hy
  have hζm := asIdeal_eq_map_maximalIdeal p OY X 𝒳 η φ hφ j hj ζ hζ
  obtain ⟨ι, hι, hι𝒪, hR, hOY⟩ :=
    exists_ringHom_eq_localization p OY X 𝒳 η hη φ hφ j hj x hx y hy ζ hζ
  refine ⟨S, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ι, ψ, hι,
    hι𝒪, ?_, ?_⟩
  · rw [hR]
    simp only [ne_eq, hψ]
  · rw [hOY, hζm]

/-- **(b) The residue disk at a closed point of the special fibre** (part of `exists_modelDisks`;
draft §3, `metrodisks.tex` l.62–80 and l.95–102). Let `x` be a closed point of `𝒳_s` and `P` the
place of `F_0` centred at `x`. There is a residue disk `D` of `O_Y` (`ResidueDisk`) with
`R = 𝒪_{𝒳,x}`, whose coordinate `t` has a residue of order `1` at `P`, and whose expansion
reduces to the `t̄`-adic expansion at `P`: for `g ∈ R` with expansion `Σ g_i T^i` and every `m`,
`ḡ − Σ_{i<m} ḡ_i t̄^i` is `0` or has order at least `m` at `P`.

Proof. (b1) `exists_standardEtaleChart` gives a standard étale chart `S` at `x` over
`𝒪_{ℂ_p}[t]`, in which `𝒪_{𝒳,x}` and `O_Y` are localizations of `S`. From it,
`exists_residueDisk_of_standardEtale` (`ChartDisk.lean`) builds the disk: Hensel lifting
gives the expansion, and its reduction modulo `𝔪` is the `t̄`-adic expansion in
`𝒪_{𝒳_s,x}`. -/
theorem exists_residueDisk_eq_localSubring (x : 𝒳.sch.left)
    (hx : φ.base (IsLocalRing.closedPoint OY.1) ⤳ x) (hxc : IsClosed ({x} : Set 𝒳.sch.left))
    (P : TauCeti.Place (κ p) (ResidueField OY.1)) (hP : IsCentre φ x P) :
    ∃ D : ResidueDisk OY, D.R = localSubring φ x ∧
      P.ord (residue OY.1 ⟨D.t, D.le_OY D.t.2⟩) = 1 ∧
      ∀ (g : D.R) (m : ℕ),
        residue OY.1 ⟨g, D.le_OY g.2⟩ -
            ∑ i ∈ Finset.range m, algebraMap (κ p) (ResidueField OY.1)
              (residue (PadicComplexInt p) (PowerSeries.coeff i (D.expand g))) *
              residue OY.1 ⟨D.t, D.le_OY D.t.2⟩ ^ i = 0 ∨
          (m : ℤ) ≤ P.ord (residue OY.1 ⟨g, D.le_OY g.2⟩ -
            ∑ i ∈ Finset.range m, algebraMap (κ p) (ResidueField OY.1)
              (residue (PadicComplexInt p) (PowerSeries.coeff i (D.expand g))) *
              residue OY.1 ⟨D.t, D.le_OY D.t.2⟩ ^ i) := by
  obtain ⟨S, _, _, _, _, _, ι, ψ, hι, hι𝒪, hR, hOY⟩ :=
    exists_standardEtaleChart p OY X 𝒳 η hη φ hφ x hx hxc
  exact exists_residueDisk_of_standardEtale OY (localSubring φ x) ι ψ hι hι𝒪 hR hOY P
    fun g hg => hP g hg

/-- **(c1) Membership in `𝒪_{𝒳,x}` from the orders on the tube of `x`** (part of
`exists_isUnit_localSubring`; draft §3, `metrodisks.tex` l.62–80). Let `x` be a point of `𝒳_s`.
The tube `]x[` consists of the places `Q` of `F/ℂ_p` whose centre on `𝒳` specializes to `x`; here
this is said as: some valuation subring `W ⊂ 𝒪_Q` over `𝒪_{ℂ_p}` contains `𝒪_{𝒳,x}`. (Such a `W`
is the composite of `𝒪_Q` with `𝒪_{ℂ_p}` on the residue field `ℂ_p` of `Q`.) If `g ∈ O_Y` has
`ord_Q g ≥ 0` at every `Q` in `]x[`, then `g ∈ 𝒪_{𝒳,x}`.

Proof. At the generic point `ξ` use the stalk isomorphism. Otherwise take a standard étale
chart `S` at the closed point `x` and write `J = 𝔪S` for the prime of the special fibre.
* Invert the nonzero constants in the local ring. The result is normal by smoothness.
  If it does not contain `g`, a valuation ring containing it but missing `g` defines
  a place of the function field. Refine the valuation on its residue field so that
  it lies over the base valuation ring and still contains the original local ring.
  This puts the place in the tube, contradicting the hypothesis (`ChartHorizontal`).
* We now have `g s c = a` for `s, a ∈ S`, with `s` nonvanishing at `x` and `c` a nonzero
  constant. Since `g ∈ S_J`, some `u ∉ J` has `u a ∈ cS`. Such `u` is regular modulo
  `c` by flatness over the polynomial ring (`ChartVertical`), so `a ∈ cS`. -/
theorem mem_localSubring_of_forall_ord_nonneg (x : 𝒳.sch.left)
    (hx : φ.base (IsLocalRing.closedPoint OY.1) ⤳ x) (g : F) (hg : g ∈ OY.1)
    (hQ : ∀ Q : TauCeti.Place ℂ_[p] F,
      (∃ W : OverInt p F, W.1 ≤ Q.integers ∧ localSubring φ x ≤ W.1.toSubring) →
        0 ≤ Q.ord g) :
    g ∈ localSubring φ x := by
  by_cases hxξ : x = φ.base (IsLocalRing.closedPoint OY.1)
  · subst x
    rw [mem_localSubring_iff hx, Scheme.stalkTo_rfl]
    obtain ⟨t, ht⟩ := hφ.bijective_stalkClosedPointTo.2 ⟨g, hg⟩
    exact ⟨t, congrArg Subtype.val ht⟩
  obtain ⟨S, _, _, _, _, _, ι, ψ, hι, hι𝒪, hR, hOY⟩ :=
    exists_standardEtaleChart p OY X 𝒳 η hη φ hφ x hx (hφ.isClosed_singleton hη hx hxξ)
  have : IsDomain S := hι.isDomain ι
  have : Algebra.Smooth (PadicComplexInt p) S :=
    Algebra.Smooth.comp _ (MvPolynomial (Fin 1) (PadicComplexInt p)) S
  let J := (maximalIdeal (PadicComplexInt p)).map (algebraMap _ S)
  have hmem : ∀ z, z ∈ OY.1 ↔ ∃ a s : S, s ∉ J ∧ z * ι s = ι a := fun z ↦ by
    rw [← SetLike.mem_coe, hOY]; rfl
  -- Invert the nonzero constants, then apply the order hypothesis.
  obtain ⟨T, _, hAT, hk, hT⟩ := exists_normal_subring_of_chart (localSubring φ x)
    ι ψ hι hι𝒪 hR OY.1 (by
      intro z hz
      obtain ⟨a, s, hs, ha⟩ := (hmem z).mp hz
      exact ⟨a, s, fun h ↦ hs (h ▸ J.zero_mem), ha⟩)
  have hgT := mem_of_forall_ord_nonneg (X.isFunctionField_of_flat_mono η hη)
    (localSubring φ x) ι ψ hι hι𝒪 hR T hAT hk g hQ
  obtain ⟨a, s, c, hs, hc, ha⟩ := hT g hgT
  -- The second expression for g, regular at the generic point of the special fibre,
  -- shows that the constant denominator c divides a already in the chart ring.
  obtain ⟨r, u, hu, hr⟩ := (hmem g).mp hg
  have hua : u * a ∈ Ideal.span {algebraMap (PadicComplexInt p) S c} := by
    refine Ideal.mem_span_singleton.mpr ⟨r * s, hι ?_⟩
    rw [map_mul, map_mul, map_mul, ← ha, ← hr]
    ring
  have hJ := isPrime_of_localization_eq_subring ι hι OY.1.toSubring J hmem
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp
    (mem_span_of_mul_mem_of_isStandardEtale hJ hc hu a hua)
  have hc' : ι (algebraMap _ S c) ≠ 0 := by
    rw [hι𝒪]
    exact (map_ne_zero _).mpr (fun h ↦ hc (Subtype.ext h))
  rw [← SetLike.mem_coe, hR]
  refine ⟨b, s, hs, mul_right_cancel₀ hc' ?_⟩
  rw [ha, hb, map_mul, mul_comm]

/-- **(c2) The equation of a section through `x`** (part of `exists_isUnit_localSubring`; draft
§3, `metrodisks.tex` l.62–80). Let `x` be a point of `𝒳_s` and `Q` a place of `F/ℂ_p` in the tube
`]x[`: some valuation subring `W ⊂ 𝒪_Q` over `𝒪_{ℂ_p}` contains `𝒪_{𝒳,x}` (as in
`mem_localSubring_of_forall_ord_nonneg`). There is `π ∈ F^×` with `|π|_Y = 1` and `ord_Q π = 1`,
and with `ord_{Q'} π = 0` at every other place `Q'` of `]x[`.

Proof. Passing to a closed specialization only enlarges the tube, so choose a standard étale
chart at such a point. Evaluation at `Q` gives a section over the valuation ring reducing to
the chart point. Take `π = t - t(Q)` for the chart coordinate `t`. Its expansion on the
special fibre is the parameter, so it is a unit at the generic point of that fibre.
The étale diagonal gives the section ideal `(π)` in the local ring. Factoring out powers of
`π` shows that its order at `Q` is one and that any place in the tube where it has positive
order agrees with `Q` (`ChartSection.lean`). -/
theorem exists_ord_eq_one_of_le_localSubring (x : 𝒳.sch.left)
    (hx : φ.base (IsLocalRing.closedPoint OY.1) ⤳ x) (Q : TauCeti.Place ℂ_[p] F)
    (hQ : ∃ W : OverInt p F, W.1 ≤ Q.integers ∧ localSubring φ x ≤ W.1.toSubring) :
    ∃ π : Fˣ, OY.1.valuation (π : F) = 1 ∧ Q.ord (π : F) = 1 ∧
      ∀ Q' : TauCeti.Place ℂ_[p] F,
        (∃ W : OverInt p F, W.1 ≤ Q'.integers ∧ localSubring φ x ≤ W.1.toSubring) →
          Q' ≠ Q → Q'.ord (π : F) = 0 := by
  obtain ⟨y, hy, hyc, hle⟩ := exists_closed_specialization_localSubring_le x hx
  obtain ⟨S, _, _, _, _, _, ι, ψ, hι, hι𝒪, hR, hOY⟩ :=
    exists_standardEtaleChart p OY X 𝒳 η hη φ hφ y hy hyc
  let A := localSubring φ y
  have hA (a : S) : ι a ∈ A := by
    change ι a ∈ localSubring φ y
    rw [← SetLike.mem_coe, hR]
    exact ⟨a, 1, by simp, by simp⟩
  have hfrac := exists_mul_eq_of_chart OY A ι hι hA hOY
  obtain ⟨W, hWQ, hAW⟩ := hQ
  obtain ⟨e, he, heQ⟩ := exists_chart_evaluation_of_overInt
    (X.isFunctionField_of_flat_mono η hη) A ι ψ hι hι𝒪 hR Q ⟨W, hWQ, hle.trans hAW⟩
  let t := algebraMap (MvPolynomial (Fin 1) (PadicComplexInt p)) S (MvPolynomial.X 0)
  let r := t - algebraMap (PadicComplexInt p) S (e t)
  have hval : OY.1.valuation (ι r) = 1 :=
    valuation_eq_one_of_coordinate OY ι hι hOY ψ (e t) (he t)
  have hr0 : ι r ≠ 0 := by
    intro hz
    rw [hz, map_zero] at hval
    exact zero_ne_one hval
  have hp := heQ r (by simp [r]) hr0
  have hd := exists_const_add_mul_of_chart_division A ι ψ hι hι𝒪 hR e he r
    (exists_mul_eq_coordinate_mul_of_isStandardEtale e)
  let π := Units.mk0 _ hr0
  obtain ⟨hπ, hπ'⟩ := ord_eq_one_and_ord_eq_zero_of_section_equation Q A
    (fun _ ha ↦ hWQ (hAW (hle ha))) hfrac π hp (hA r) hd
  refine ⟨π, hval, hπ, ?_⟩
  rintro Q' ⟨W', hWQ', hAW'⟩
  exact hπ' Q' fun _ ha ↦ hWQ' (hAW' (hle ha))

/-- **(c) A local frame for `f` at a point of the special fibre** (part of `exists_modelDisks`;
draft §3, `metrodisks.tex` l.62–80). Let `f ∈ F^×` have `|f|_Y = 1` and `div f = p^N D`. At every
point `x` of `𝒳_s` there is `h ∈ F^×` with `|h|_Y = 1` such that `a = f h^{p^N}` is a unit of
`𝒪_{𝒳,x}`.

Proof. For `x = ξ`, take `h = 1`, as `𝒪_{𝒳,ξ} = O_Y`. For a closed point `x`, the closure in `𝒳`
of each point `Q_j` of `D` that specializes to `x` is a section of `𝒳 → Spec 𝒪_{ℂ_p}` through
`x`, cut out near `x` by one equation `π_j ∈ 𝒪_{𝒳,x}` (a section of a smooth curve is an
effective Cartier divisor), and `π_j` is a unit at `ξ`. With `h = Π π_j^{−n_j}`, where
`D = Σ n_j Q_j` near `x`, `a = f h^{p^N}` has neither zeros nor poles on the generic fibre of a
neighbourhood `U = Spec A` of `x`, and `|a|_Y = 1`. So `a, a⁻¹ ∈ A[1/p]`, and their sup norms on
the generic fibre of `U` equal their Gauss norms at `ξ`, as `U_s` is reduced and irreducible. So
`a, a⁻¹ ∈ A`. -/
theorem exists_isUnit_localSubring (hF : TauCeti.IsFunctionField ℂ_[p] F) (x : 𝒳.sch.left)
    (hx : φ.base (IsLocalRing.closedPoint OY.1) ⤳ x) {N : ℕ} (f : Fˣ)
    (hfY : OY.1.valuation f = 1)
    (hdiv : ∃ D : TauCeti.Divisor ℂ_[p] F, TauCeti.Divisor.principal hF f = ((p ^ N : ℕ) : ℤ) • D) :
    ∃ h : Fˣ, OY.1.valuation h = 1 ∧ (f : F) * (h : F) ^ (p ^ N) ∈ localSubring φ x ∧
      ((f : F) * (h : F) ^ (p ^ N))⁻¹ ∈ localSubring φ x := by
  classical
  obtain ⟨D, hD⟩ := hdiv
  -- `T Q`: the place `Q` lies in the tube `]x[`
  let T : TauCeti.Place ℂ_[p] F → Prop := fun Q =>
    ∃ W : OverInt p F, W.1 ≤ Q.integers ∧ localSubring φ x ≤ W.1.toSubring
  have hord : ∀ Q : TauCeti.Place ℂ_[p] F, Q.ord (f : F) = ((p ^ N : ℕ) : ℤ) * D Q := by
    intro Q
    have := TauCeti.Divisor.coeff_principal hF f Q
    rw [hD] at this
    rw [← this]
    rfl
  -- an equation `π Q` of the section through `x` of each place `Q` of the tube
  choose π hπY hπQ hπQ' using fun Q (hQ : T Q) =>
    exists_ord_eq_one_of_le_localSubring p OY X 𝒳 η hη φ hφ x hx Q hQ
  let π' : TauCeti.Place ℂ_[p] F → Fˣ := fun Q => if hQ : T Q then π Q hQ else 1
  have hπ'Y : ∀ Q, OY.1.valuation (π' Q : F) = 1 := by
    intro Q
    by_cases hQ : T Q
    · simp only [π', hQ, dite_true, hπY]
    · simp only [π', hQ, dite_false, Units.val_one, map_one]
  have hπ'ord : ∀ Q Q', T Q → T Q' → Q'.ord (π' Q : F) = if Q' = Q then 1 else 0 := by
    intro Q Q' hQ hQ'
    simp only [π', hQ, dite_true]
    split_ifs with h
    · rw [h]
      exact hπQ Q hQ
    · exact hπQ' Q hQ Q' hQ' h
  let S : Finset (TauCeti.Place ℂ_[p] F) := D.support.filter T
  let h : Fˣ := ∏ Q ∈ S, π' Q ^ (-D Q)
  let a : Fˣ := f * h ^ (p ^ N)
  have ha : (a : F) = (f : F) * (h : F) ^ (p ^ N) := by
    simp only [a, Units.val_mul, Units.val_pow_eq_pow_val]
  have hhY : OY.1.valuation (h : F) = 1 := by
    simp only [h, Units.coe_prod, map_prod, Units.val_zpow_eq_zpow_val, map_zpow₀, hπ'Y,
      one_zpow, Finset.prod_const_one]
  have haY : OY.1.valuation (a : F) = 1 := by
    rw [ha, map_mul, map_pow, hfY, hhY, one_pow, one_mul]
  -- `a` has order `0` at every place of the tube
  have haord : ∀ Q', T Q' → Q'.ord (a : F) = 0 := by
    intro Q' hQ'
    rw [← TauCeti.Place.ordAddMonoidHom_apply]
    simp only [a, h, ofMul_mul, ofMul_pow, ofMul_prod, ofMul_zpow, map_add, map_nsmul,
      map_sum, map_zsmul, TauCeti.Place.ordAddMonoidHom_apply, smul_eq_mul, nsmul_eq_mul]
    have hsum : ∑ Q ∈ S, -D Q * Q'.ord (π' Q : F) = ∑ Q ∈ S, if Q' = Q then -D Q else 0 := by
      refine Finset.sum_congr rfl fun Q hQS => ?_
      rw [hπ'ord Q Q' (Finset.mem_filter.1 hQS).2 hQ']
      split_ifs <;> simp
    rw [hsum, Finset.sum_ite_eq, hord]
    split_ifs with hQ'S
    · push_cast
      ring
    · have : D Q' = 0 := by
        by_contra hne
        exact hQ'S (Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 hne, hQ'⟩)
      rw [this]
      simp
  refine ⟨h, hhY, ?_, ?_⟩
  · rw [← ha]
    refine mem_localSubring_of_forall_ord_nonneg p OY X 𝒳 η hη φ hφ x hx _ ?_ ?_
    · rw [← ValuationSubring.valuation_le_one_iff, haY]
    · intro Q' hQ'
      rw [haord Q' hQ']
  · rw [← ha]
    refine mem_localSubring_of_forall_ord_nonneg p OY X 𝒳 η hη φ hφ x hx _ ?_ ?_
    · rw [← ValuationSubring.valuation_le_one_iff, map_inv₀, haY, inv_one]
    · intro Q' hQ'
      rw [TauCeti.Place.ord_inv, haord Q' hQ', neg_zero]

/-- **(d) The local rings at two points of the special fibre lie together only in `O_Y`** (part of
`exists_modelDisks`; draft §3, `metrodisks.tex` l.95–102). Let `x ≠ x'` be points of `𝒳_s`. A
valuation subring `W` of `F` over `𝒪_{ℂ_p}` that contains `𝒪_{𝒳,x}` and `𝒪_{𝒳,x'}` is `O_Y`.

Proof. `𝒳` is proper over `𝒪_{ℂ_p}`, so `W` has a centre `z` on `𝒳` (valuative criterion of
properness: Hartshorne II.4.7; Stacks 0BX5), and `z` lies in `𝒳_s` as `W` lies over
`𝒪_{ℂ_p}`. Since `W ⊇ 𝒪_{𝒳,x}`, the map `Spec W → 𝒳` factors through `Spec 𝒪_{𝒳,x}` (valuative
criterion of separatedness), so `z ⤳ x`; likewise `z ⤳ x'`. In the curve `𝒳_s`, a point that
generizes two different points is `ξ`. So `W` dominates `𝒪_{𝒳,ξ} = O_Y`, a valuation ring of `F`,
and `W = O_Y`. -/
theorem eq_of_le_localSubring (x x' : 𝒳.sch.left)
    (hx : φ.base (IsLocalRing.closedPoint OY.1) ⤳ x)
    (hx' : φ.base (IsLocalRing.closedPoint OY.1) ⤳ x') (hne : x ≠ x') (W : OverInt p F)
    (hW : localSubring φ x ≤ W.1.toSubring) (hW' : localSubring φ x' ≤ W.1.toSubring) :
    W = OY := by
  -- `l : Spec W → 𝒳` maps the closed point to a point `z` with `z ⤳ x` and `z ⤳ x'`
  obtain ⟨l, hl, hlx⟩ := exists_extends_of_localSubring_le hφ.1 hx hW
  obtain ⟨l', hl', hlx'⟩ := exists_extends_of_localSubring_le hφ.1 hx' hW'
  obtain rfl := eq_of_extends hl hl'
  have hz := hφ.2.1 _ (apply_closedPoint_of_extends hl)
  -- so `z = ξ`
  refine hφ.eq_of_apply_closedPoint_eq hl ?_
  rcases hφ.eq_or_eq_of_specializes hη hz hlx with h | h
  · exact h
  · exact (hφ.eq_or_eq_of_specializes hη hz hlx').resolve_right fun h' => hne (h.symm.trans h')

end Parts

/-- **The residue disks of a good model** (draft §3, `metrodisks.tex` l.62–80 and l.95–102; the
geometric part of D3.8, #869).

Setting: `F/ℂ_p` is the function field of a curve `X` (through the flat monomorphism
`η : Spec F → X`), `𝒳` is a good model of `X` over `𝒪_{ℂ_p}`, and `O_Y` is the valuation of the
generic point `ξ` of its special fibre (`GoodModel.IsSpecialFibreValuation`). Its residue field
`F_0` is a function field over `κ = 𝔽̄_p`. Let `f ∈ F^×` have `|f|_Y = 1` and
`div f ∈ p^N Div(F)`.

Claim: to every place `P` of `F_0` belong a residue disk `D_P` of `O_Y` (`ResidueDisk`) and
`h_P ∈ F^×` such that:
* the residue `t̄` of the coordinate `t` of `D_P` has order `1` at `P`;
* for every `g` in the ring `R` of `D_P`, with expansion `Σ g_i T^i`, and every `m`, the element
  `ḡ − Σ_{i<m} ḡ_i t̄^i` of `F_0` is `0` or has order at least `m` at `P`. Here `ḡ_i ∈ κ` is the
  residue of `g_i ∈ 𝒪_{ℂ_p}`;
* `|h_P|_Y = 1`, the frame `a = f h_P^{p^N}` lies in `R`, and `ā` has order `0` at `P`;
* for `P ≠ Q`, a valuation subring over `𝒪_{ℂ_p}` that contains the rings of `D_P` and `D_Q` is
  `O_Y`.

Proof. `O_Y = 𝒪_{𝒳,ξ}` by `hY`, and `F_0` is the function field of the smooth proper connected
curve `𝒳_s` over the algebraically closed `κ`. So the places of `F_0` are the closed points `x` of
`𝒳_s`, with `𝒪_P = 𝒪_{𝒳_s,x}`.
* Disk. Take `R = 𝒪_{𝒳,x}`. A standard-smooth chart makes `𝒪_{ℂ_p}[t] → 𝒪_{𝒳,x}` étale at `x`
  for some `t` whose residue is a uniformizer at `x`. The section `x` of
  `𝒪_{𝒳,x} ⊗ κ → κ` lifts along the étale map to `𝒪_{𝒳,x} → 𝒪_{ℂ_p}[[T]]`, `t ↦ T`, since
  `𝒪_{ℂ_p}[[T]]` is Henselian (`T`-adically complete over the Henselian `𝒪_{ℂ_p}`). Modulo `𝔪`
  this is the completion `𝒪_{𝒳_s,x} → κ[[t̄]]`, which gives the second property and the field
  `mem_nonunits_iff` of `ResidueDisk`. The expansion is injective: an element in its kernel
  vanishes on the residue disk `]x[` of the generic fibre, which is infinite.
* Frame. Write `div f = p^N D` on `X`. The closure in `𝒳` of each point of `D` is a section of
  `𝒳 → Spec 𝒪_{ℂ_p}`, cut out near `x` by one equation `π_j ∈ 𝒪_{𝒳,x}` that is a unit at `ξ`.
  With `h_P = Π π_j^{−n_j}`, `f h_P^{p^N}` is a unit on the generic fibre near `x` and at `ξ`,
  hence a unit of `𝒪_{𝒳,x}`: the model is normal, and the sup norm on an affinoid of the generic
  fibre is the Gauss norm at `ξ`.
* Disjointness. A valuation subring `W` over `𝒪_{ℂ_p}` has a centre `z` on the proper `𝒳`, in
  `𝒳_s`. If `W` contains `𝒪_{𝒳,x}` and `𝒪_{𝒳,x'}`, then `z` generizes both `x` and `x'`. For
  `x ≠ x'` this forces `z = ξ`, so `W` dominates the valuation ring `𝒪_{𝒳,ξ} = O_Y`, and
  `W = O_Y`.

The proof below assembles the claim from the parts (a), (a′), (b), (c) and (d) above. -/
theorem exists_modelDisks {F : Type} [Field F] [Algebra ℂ_[p] F]
    (hF : TauCeti.IsFunctionField ℂ_[p] F) (OY : OverInt p F)
    (X : SmoothProjCurve ℂ_[p]) (𝒳 : X.GoodModel (PadicComplexInt p))
    (η : SAV.spec ℂ_[p] F ⟶ X.toOver) (hη : Flat η.left ∧ Mono η.left)
    (hY : 𝒳.IsSpecialFibreValuation η OY)
    (hF0 : TauCeti.IsFunctionField (κ p) (ResidueField OY.1)) {N : ℕ} (f : Fˣ)
    (hfY : OY.1.valuation f = 1)
    (hdiv : ∃ D : TauCeti.Divisor ℂ_[p] F, TauCeti.Divisor.principal hF f = ((p ^ N : ℕ) : ℤ) • D) :
    ∃ (D : TauCeti.Place (κ p) (ResidueField OY.1) → ResidueDisk OY)
      (h : TauCeti.Place (κ p) (ResidueField OY.1) → Fˣ),
      (∀ P : TauCeti.Place (κ p) (ResidueField OY.1),
        P.ord (residue OY.1 ⟨(D P).t, (D P).le_OY (D P).t.2⟩) = 1) ∧
      (∀ (P : TauCeti.Place (κ p) (ResidueField OY.1)) (g : (D P).R) (m : ℕ),
        residue OY.1 ⟨g, (D P).le_OY g.2⟩ -
            ∑ i ∈ Finset.range m, algebraMap (κ p) (ResidueField OY.1)
              (residue (PadicComplexInt p) (PowerSeries.coeff i ((D P).expand g))) *
              residue OY.1 ⟨(D P).t, (D P).le_OY (D P).t.2⟩ ^ i = 0 ∨
          (m : ℤ) ≤ P.ord (residue OY.1 ⟨g, (D P).le_OY g.2⟩ -
            ∑ i ∈ Finset.range m, algebraMap (κ p) (ResidueField OY.1)
              (residue (PadicComplexInt p) (PowerSeries.coeff i ((D P).expand g))) *
              residue OY.1 ⟨(D P).t, (D P).le_OY (D P).t.2⟩ ^ i)) ∧
      (∀ P : TauCeti.Place (κ p) (ResidueField OY.1), OY.1.valuation (h P) = 1) ∧
      (∀ P : TauCeti.Place (κ p) (ResidueField OY.1),
        ∃ ha : (f : F) * (h P : F) ^ (p ^ N) ∈ (D P).R,
          P.ord (residue OY.1 ⟨_, (D P).le_OY ha⟩) = 0) ∧
      (∀ P Q : TauCeti.Place (κ p) (ResidueField OY.1), P ≠ Q → ∀ W : OverInt p F,
        (D P).R ≤ W.1.toSubring → (D Q).R ≤ W.1.toSubring → W = OY) := by
  classical
  obtain ⟨φ, hφ⟩ := hY
  -- the centre `x_P` of each place, the disk at it and a frame there
  choose x hx hxc hC using fun P => exists_isCentre p OY X 𝒳 η hη φ hφ hF0 P
  choose D hDR ht hexp using fun P =>
    exists_residueDisk_eq_localSubring p OY X 𝒳 η hη φ hφ (x P) (hx P) (hxc P) P (hC P)
  choose h hhY hmem hinv using fun P =>
    exists_isUnit_localSubring p OY X 𝒳 η hη φ hφ hF (x P) (hx P) f hfY hdiv
  refine ⟨D, h, ht, hexp, hhY, fun P => ?_, fun P Q hPQ W hP hQ => ?_⟩
  · -- the frame `a` is a unit of `𝒪_{𝒳,x_P}`, so `ā` has order `0` at `P`
    have ha : (f : F) * (h P : F) ^ (p ^ N) ∈ (D P).R := by
      rw [hDR P]
      exact hmem P
    refine ⟨ha, ?_⟩
    set a := (f : F) * (h P : F) ^ (p ^ N) with ha_def
    have ha0 : a ≠ 0 := mul_ne_zero f.ne_zero (pow_ne_zero _ (h P).ne_zero)
    have h1 := hC P a (hmem P)
    have h2 := hC P a⁻¹ (hinv P)
    have hres : residue OY.1 ⟨a⁻¹, localSubring_le φ (x P) (hinv P)⟩ =
        (residue OY.1 ⟨a, localSubring_le φ (x P) (hmem P)⟩)⁻¹ := by
      refine eq_inv_of_mul_eq_one_left ?_
      rw [← map_mul, ← map_one (residue OY.1)]
      congr 1
      exact Subtype.ext (inv_mul_cancel₀ ha0)
    rw [hres, TauCeti.Place.ord_inv] at h2
    have h3 : P.ord (residue OY.1 ⟨a, (D P).le_OY ha⟩) =
        P.ord (residue OY.1 ⟨a, localSubring_le φ (x P) (hmem P)⟩) := rfl
    show P.ord (residue OY.1 ⟨a, (D P).le_OY ha⟩) = 0
    omega
  · -- different places have different centres
    have hne : x P ≠ x Q := by
      intro heq
      apply hPQ
      refine eq_of_isCentre p OY X 𝒳 η hη φ hφ (x Q) (hx Q) P Q ?_ (hC Q)
      rw [← heq]
      exact hC P
    exact eq_of_le_localSubring p OY X 𝒳 η hη φ hφ (x P) (x Q) (hx P) (hx Q) hne W
      (hDR P ▸ hP) (hDR Q ▸ hQ)

end SectionConjecture
