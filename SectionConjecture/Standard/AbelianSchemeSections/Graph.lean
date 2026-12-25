import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import OAI.NumberTheory.Transcendence.Geo.Smooth.PD

/-!
# Extending a generic point by studying the closed fibre of its graph
-/

open AlgebraicGeometry CategoryTheory
open IsLocalRing TopologicalSpace

namespace SectionConjecture.SectionExtension

universe u

local notation "sp[" f "]" => Spec.map (CommRingCat.ofHom f)

/-- A specialization of a fraction-field point over the closed point has a valuation
ring of the fraction field realizing that specialization. -/
private theorem exists_valuative_center {R F : Type u} [CommRing R] [IsLocalRing R]
    [Field F] [Algebra R F] {X : Scheme.{u}} (p : X ⟶ Spec (.of R))
    (x : Spec (.of F) ⟶ X) (hx : x ≫ p = sp[algebraMap R F])
    (y : X) (hy : x (closedPoint F) ⤳ y) (hyR : p y = closedPoint R) :
    ∃ (V : ValuationSubring F) (i : R →+* V), IsLocalHom i ∧
      V.subtype.comp i = algebraMap R F ∧ ∃ w : Spec (.of V) ⟶ X,
      w ≫ p = sp[i] ∧ sp[V.subtype] ≫ w = x ∧ w (closedPoint V) = y := by
  let f := X.presheaf.stalkSpecializes hy ≫ Scheme.stalkClosedPointTo x
  obtain ⟨V, hV, hloc⟩ := IsLocalRing.exists_factor_valuationRing f.hom
  let g : X.presheaf.stalk y →+* V := f.hom.codRestrict V.toSubring hV
  have : IsLocalHom g := hloc
  let w : Spec (.of V) ⟶ X := sp[g] ≫ X.fromSpecStalk y
  have hw : w (closedPoint V) = y := by
    exact (congrArg (fun a : Spec (X.presheaf.stalk y) ↦ X.fromSpecStalk y a)
      (Spec_closedPoint (f := CommRingCat.ofHom g))).trans (Scheme.fromSpecStalk_closedPoint (x := y))
  have hg : CommRingCat.ofHom g ≫ CommRingCat.ofHom V.subtype = f := by
    ext _
    rfl
  have hgen : sp[V.subtype] ≫ w = x := by
    change sp[V.subtype] ≫ sp[g] ≫ X.fromSpecStalk y = x
    rw [← Category.assoc, ← Spec.map_comp, hg]
    change Spec.map (X.presheaf.stalkSpecializes hy ≫ Scheme.stalkClosedPointTo x) ≫
      X.fromSpecStalk y = x
    rw [Spec.map_comp, Category.assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
      Scheme.Spec_stalkClosedPointTo_fromSpecStalk]
  obtain ⟨i, hi⟩ := Spec.map_surjective (w ≫ p)
  have hiloc : IsLocalHom i.hom := (IsLocalRing.isLocalHom_iff_comap_closedPoint _).mpr (by
    change Spec.map i (closedPoint V) = closedPoint R
    exact (congrArg (fun a : Spec (.of V) ⟶ Spec (.of R) ↦ a (closedPoint V)) hi).trans
      ((congrArg p hw).trans hyR))
  have hicomp : V.subtype.comp i.hom = algebraMap R F := by
    change (i ≫ CommRingCat.ofHom V.subtype).hom = _
    have he : i ≫ CommRingCat.ofHom V.subtype = CommRingCat.ofHom (algebraMap R F) := by
      apply Spec.map_injective
      rw [Spec.map_comp, hi, ← Category.assoc, hgen, hx]
    exact congrArg CommRingCat.Hom.hom he
  exact ⟨V, i.hom, hiloc, hicomp, w, hi.symm, hgen, hw⟩

/-- A closed subset of a Noetherian scheme made up of closed points is finite. -/
private theorem finite_of_closed_points {Y : Scheme.{u}} [NoetherianSpace Y] {s : Set Y}
    (hs : IsClosed s) (h : ∀ y ∈ s, IsClosed ({y} : Set Y)) : s.Finite := by
  obtain ⟨C, hC, hclosed, hirr, he⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible hs
  rw [he]
  refine hC.sUnion fun t ht ↦ ?_
  let y := (hirr t ht).genericPoint
  have hyt : IsGenericPoint y t := (hirr t ht).isGenericPoint_genericPoint (hclosed t ht)
  have hys : y ∈ s := he.symm ▸ Set.mem_sUnion_of_mem hyt.mem ht
  have ht' : t = {y} := hyt.symm.trans (h y hys).closure_eq
  rw [ht']
  exact Set.finite_singleton y

/-- An integral morphism over a normal domain admits a section extending any
fraction-field point over the generic point. -/
private theorem exists_extension_of_isIntegralHom {R F : Type u}
    [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [Field F] [Algebra R F] [IsFractionRing R F] {Y : Scheme.{u}}
    (q : Y ⟶ Spec (.of R)) [IsIntegralHom q] (x : Spec (.of F) ⟶ Y)
    (hx : x ≫ q = sp[algebraMap R F]) :
    ∃ z : Spec (.of R) ⟶ Y, z ≫ q = 𝟙 _ ∧ sp[algebraMap R F] ≫ z = x := by
  have : IsAffine Y := isAffine_of_isAffineHom q
  let e := Y.isoSpec
  let a := Spec.preimage (e.inv ≫ q)
  let b := Spec.preimage (x ≫ e.hom)
  have ha : Spec.map a = e.inv ≫ q := Spec.map_preimage _
  have hb : Spec.map b = x ≫ e.hom := Spec.map_preimage _
  have hab : a ≫ b = CommRingCat.ofHom (algebraMap R F) := by
    apply Spec.map_injective
    rw [Spec.map_comp, hb, ha]
    simpa only [Category.assoc, Iso.hom_inv_id_assoc] using hx
  let : Algebra R Γ(Y, ⊤) := a.hom.toAlgebra
  have hint : a.hom.IsIntegral := by
    apply IsIntegralHom.SpecMap_iff.mp
    rw [ha]
    infer_instance
  let g : Γ(Y, ⊤) →ₐ[R] F :=
    { toRingHom := b.hom
      commutes' := fun r ↦ congrArg (fun f : CommRingCat.of R ⟶ CommRingCat.of F ↦ f.hom r) hab }
  let g₀ := g.codRestrict (⊥ : Subalgebra R F) fun v ↦
    Algebra.mem_bot.mpr ((isIntegrallyClosed_iff F).mp inferInstance
      (IsIntegral.map g (show IsIntegral R v from hint v)))
  let d := Algebra.botEquivOfInjective (IsFractionRing.injective R F)
  let c := d.toAlgHom.comp g₀
  have hc (v : Γ(Y, ⊤)) : algebraMap R F (c v) = b.hom v := by
    have hh := d.symm.commutes (c v)
    change d.symm (d (g₀ v)) = algebraMap R (⊥ : Subalgebra R F) (c v) at hh
    rw [AlgEquiv.symm_apply_apply] at hh
    exact congrArg Subtype.val hh.symm
  have hca : a ≫ CommRingCat.ofHom c.toRingHom = 𝟙 _ :=
    CommRingCat.hom_ext (RingHom.ext fun r ↦ c.commutes r)
  have hbc : CommRingCat.ofHom c.toRingHom ≫ CommRingCat.ofHom (algebraMap R F) = b :=
    CommRingCat.hom_ext (RingHom.ext hc)
  refine ⟨sp[c.toRingHom] ≫ e.inv, ?_, ?_⟩
  · rw [Category.assoc, ← ha, ← Spec.map_comp, hca, Spec.map_id]
  · rw [← Category.assoc, ← Spec.map_comp, hbc, hb, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]

/-- If every valuation centre of a generic point over the closed point is closed,
its graph has finite closed fibre, so the generic point extends over the normal
local base. This is the finite graph argument of Liu, §4.4, Corollary 4.3,
applied over an integrally closed local domain. -/
theorem exists_extension_of_closed_centers_of_normal {R F : Type u} [CommRing R]
    [IsLocalRing R] [IsNoetherianRing R] [IsDomain R] [IsIntegrallyClosed R]
    [Field F] [Algebra R F] [IsFractionRing R F] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of R)) [IsProper p] (x : Spec (.of F) ⟶ X)
    (hx : x ≫ p = sp[algebraMap R F])
    (h : ∀ (V : ValuationSubring F) (i : R →+* V), IsLocalHom i →
      V.subtype.comp i = algebraMap R F → ∀ w : Spec (.of V) ⟶ X,
      w ≫ p = sp[i] → sp[V.subtype] ≫ w = x → IsClosed ({w (closedPoint V)} : Set X)) :
    ∃ z : Spec (.of R) ⟶ X, z ≫ p = 𝟙 _ ∧ sp[algebraMap R F] ≫ z = x := by
  let q := x.imageι ≫ p
  have : IsProper q := inferInstanceAs (IsProper (x.imageι ≫ p))
  have : IsNoetherian x.image :=
    { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian q
      toCompactSpace := QuasiCompact.compactSpace_of_compactSpace q }
  have hq : (q ⁻¹' {closedPoint R}).Finite := by
    refine finite_of_closed_points ((isClosed_singleton_closedPoint (R := R)).preimage q.continuous)
      fun y hy ↦ ?_
    have hr : Set.range x = {x (closedPoint F)} :=
      Set.range_eq_singleton fun v ↦ congrArg x (Subsingleton.elim v _)
    have hspecial : x (closedPoint F) ⤳ x.imageι y := by
      have hy' : x.imageι y ∈ Set.range x.imageι := ⟨y, rfl⟩
      rw [Scheme.IdealSheafData.range_subschemeι, Scheme.Hom.support_ker, hr] at hy'
      exact specializes_iff_mem_closure.mpr hy'
    obtain ⟨V, i, hloc, hi, w, hw, hwgen, hwc⟩ :=
      exists_valuative_center p x hx (x.imageι y) hspecial hy
    have hclosed := h V i hloc hi w hw hwgen
    rw [hwc] at hclosed
    have heq : x.imageι ⁻¹' ({x.imageι y} : Set X) = {y} := by
      ext u
      simp only [Set.mem_preimage, Set.mem_singleton_iff,
        x.imageι.isClosedEmbedding.injective.eq_iff]
    rw [← heq]
    exact hclosed.preimage x.imageι.continuous
  obtain ⟨U, hU, hfin⟩ := exists_isFinite_morphismRestrict_of_finite_preimage_singleton q
    (closedPoint R) hq
  have htop : U = ⊤ := IsLocalRing.closed_point_mem_iff.mp hU
  have : IsFinite q := by
    have : IsIso U.ι := by
      subst U
      exact inferInstanceAs (IsIso (Scheme.topIso (Spec (.of R))).hom)
    have hpre : q ⁻¹ᵁ U = ⊤ := by simp [htop]
    have : IsIso (q ⁻¹ᵁ U).ι := by
      rw [hpre]
      exact inferInstanceAs (IsIso (Scheme.topIso x.image).hom)
    have : IsFinite ((q ⁻¹ᵁ U).ι ≫ q) := by
      rw [← morphismRestrict_ι]
      infer_instance
    have : IsFinite (inv (q ⁻¹ᵁ U).ι ≫ (q ⁻¹ᵁ U).ι ≫ q) := inferInstance
    simpa only [IsIso.inv_hom_id_assoc] using this
  have hqgen : x.toImage ≫ q = sp[algebraMap R F] := by
    rw [← Category.assoc, x.toImage_imageι, hx]
  obtain ⟨z, hz, hzgen⟩ := exists_extension_of_isIntegralHom q x.toImage hqgen
  refine ⟨z ≫ x.imageι, ?_, ?_⟩
  · rwa [Category.assoc]
  · rw [← Category.assoc, hzgen, x.toImage_imageι]

/-- If every valuation centre of a generic point over the closed point is closed,
its graph has finite closed fibre, so the generic point extends over the regular
local base. This is the finite graph argument in `splitlocal.tex`, lines 274–277. -/
theorem exists_extension_of_closed_centers {R F : Type u} [CommRing R] [IsRegularLocalRing R]
    [Field F] [Algebra R F] [IsFractionRing R F] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of R)) [IsProper p] (x : Spec (.of F) ⟶ X)
    (hx : x ≫ p = sp[algebraMap R F])
    (h : ∀ (V : ValuationSubring F) (i : R →+* V), IsLocalHom i →
      V.subtype.comp i = algebraMap R F → ∀ w : Spec (.of V) ⟶ X,
      w ≫ p = sp[i] → sp[V.subtype] ≫ w = x → IsClosed ({w (closedPoint V)} : Set X)) :
    ∃ z : Spec (.of R) ⟶ X, z ≫ p = 𝟙 _ ∧ sp[algebraMap R F] ≫ z = x := by
  have : IsDomain R := IsRegularLocalRing.isDomain R
  have : UniqueFactorizationMonoid R := IsRegularLocalRing.uniqueFactorizationMonoid R
  exact exists_extension_of_closed_centers_of_normal p x hx h

end SectionConjecture.SectionExtension
