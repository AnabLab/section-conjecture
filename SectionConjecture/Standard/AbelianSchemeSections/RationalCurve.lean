import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.RingTheory.Valuation.LocalSubring
import TauCeti.FieldTheory.FunctionField.ConstantField
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic

/-!
# Rational curves in a proper group scheme over a field are constant

Compare a point at the independent arguments `t` and `t + u`. The difference
specializes to the identity if `u` lies in the maximal ideal or if `t` has
a pole and `u` is integral. Valuations detecting poles of a local coordinate
force translation invariance. The argument works in arbitrary characteristic.
-/

namespace SectionConjecture.SectionExtension

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj

local notation "sp[" f "]" => Spec.map (CommRingCat.ofHom f)

private abbrev affineOver (k A : Type u) [Field k] [CommRing A] [Algebra k A] :
    Over (Spec (.of k)) := Over.mk sp[algebraMap k A]

private def affineOverMap {k A B : Type u} [Field k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] (f : A →ₐ[k] B) :
    affineOver k B ⟶ affineOver k A :=
  Over.homMk sp[f.toRingHom] (by
    change sp[f.toRingHom] ≫ sp[algebraMap k A] = sp[algebraMap k B]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 1
    exact congrArg CommRingCat.ofHom f.comp_algebraMap)

private theorem affineOverMap_comp {k A B C : Type u} [Field k] [CommRing A] [CommRing B]
    [CommRing C] [Algebra k A] [Algebra k B] [Algebra k C] (f : A →ₐ[k] B) (g : B →ₐ[k] C) :
    affineOverMap (g.comp f) = affineOverMap g ≫ affineOverMap f := by
  apply Over.OverMorphism.ext
  exact Spec.map_comp (CommRingCat.ofHom f.toRingHom) (CommRingCat.ofHom g.toRingHom)

private theorem exists_valuative_extension {k A E : Type u} [Field k] [CommRing A]
    [IsDomain A] [ValuationRing A] [Field E] [Algebra k A] [Algebra k E]
    [Algebra A E] [IsScalarTower k A E] [IsFractionRing A E]
    (G : Over (Spec (.of k))) [IsProper G.hom] (x : affineOver k E ⟶ G) :
    ∃ z : affineOver k A ⟶ G,
      affineOverMap (IsScalarTower.toAlgHom k A E) ≫ z = x := by
  have hv : ValuativeCriterion.Existence G.hom := by
    have h : UniversallyClosed G.hom := inferInstance
    rw [UniversallyClosed.eq_valuativeCriterion] at h
    exact h.1
  let Q : ValuativeCommSq G.hom := {
    R := A
    K := E
    i₁ := x.left
    i₂ := sp[algebraMap k A]
    commSq := ⟨by
      rw [x.w]
      exact (affineOverMap (IsScalarTower.toAlgHom k A E)).w.symm⟩ }
  obtain ⟨z, hz, hz'⟩ := (hv Q).exists_lift
  exact ⟨Over.homMk z hz', Over.OverMorphism.ext hz⟩

private theorem pair_valuative_extensions {k E : Type u} [Field k] [Field E]
    [Algebra k E] (G : Over (Spec (.of k))) [IsProper G.hom]
    (x : affineOver k (RatFunc k) ⟶ G) (f g : RatFunc k →ₐ[k] E)
    (V : ValuationSubring E) [Algebra k V] [IsScalarTower k V E]
    (a b : V) (ha : (a : E) = f RatFunc.X) (hb : (b : E) = g RatFunc.X)
    (heq : IsLocalRing.residue V a = IsLocalRing.residue V b) :
    ∃ z w : affineOver k V ⟶ G,
      affineOverMap (IsScalarTower.toAlgHom k V E) ≫ z = affineOverMap f ≫ x ∧
      affineOverMap (IsScalarTower.toAlgHom k V E) ≫ w = affineOverMap g ≫ x ∧
      affineOverMap (IsScalarTower.toAlgHom k V (IsLocalRing.ResidueField V)) ≫ z =
        affineOverMap (IsScalarTower.toAlgHom k V (IsLocalRing.ResidueField V)) ≫ w := by
  classical
  let ev₁ : Polynomial k →ₐ[k] V := Polynomial.aeval a
  let ev₂ : Polynomial k →ₐ[k] V := Polynomial.aeval b
  let r := IsScalarTower.toAlgHom k V (IsLocalRing.ResidueField V)
  have he : r.comp ev₁ = r.comp ev₂ :=
    Polynomial.algHom_ext (by simpa [r, ev₁, ev₂] using heq)
  let p := RingHom.ker (r.comp ev₁).toRingHom
  have : p.IsPrime := RingHom.ker_isPrime _
  let A := Localization.AtPrime p
  let j : A →ₐ[Polynomial k] RatFunc k :=
    IsLocalization.liftAlgHom (M := p.primeCompl) (f := Algebra.ofId _ _) (fun z ↦
      isUnit_iff_ne_zero.mpr (fun hz ↦ z.2
        ((IsFractionRing.injective (Polynomial k) (RatFunc k) (hz.trans (map_zero _).symm)) ▸
          p.zero_mem)))
  let algA : Algebra A (RatFunc k) := j.toRingHom.toAlgebra
  let : SMul A (RatFunc k) := algA.toSMul
  have : IsScalarTower (Polynomial k) A (RatFunc k) :=
    IsScalarTower.of_algebraMap_eq fun r ↦ (j.commutes r).symm
  have : IsScalarTower k A (RatFunc k) :=
    IsScalarTower.of_algebraMap_eq fun r ↦ ((j.restrictScalars k).commutes r).symm
  have : IsFractionRing A (RatFunc k) :=
    IsFractionRing.isFractionRing_of_isLocalization p.primeCompl A (RatFunc k)
      p.primeCompl_le_nonZeroDivisors
  have : IsDedekindDomain A :=
    IsLocalization.AtPrime.isDedekindDomain (Polynomial k) p A
  have : ValuationRing A := inferInstance
  let l₁ : A →ₐ[k] V := IsLocalization.liftAlgHom (M := p.primeCompl) (f := ev₁)
    (fun z ↦ (IsLocalRing.residue_ne_zero_iff_isUnit _).mp z.2)
  let l₂ : A →ₐ[k] V := IsLocalization.liftAlgHom (M := p.primeCompl) (f := ev₂)
    (fun z ↦ (IsLocalRing.residue_ne_zero_iff_isUnit _).mp (by
      change (r.comp ev₂) (z : Polynomial k) ≠ 0
      rw [← he]
      exact z.2))
  let α := IsScalarTower.toAlgHom k V E
  let β := IsScalarTower.toAlgHom k A (RatFunc k)
  have h₁ : α.comp l₁ = f.comp β := by
    apply IsLocalization.algHom_ext p.primeCompl
    apply Polynomial.algHom_ext
    change α (l₁ (algebraMap (Polynomial k) A Polynomial.X)) =
      f (β (algebraMap (Polynomial k) A Polynomial.X))
    simp [l₁, α, β, ev₁, ← IsScalarTower.algebraMap_apply, RatFunc.algebraMap_X, ha]
  have h₂ : α.comp l₂ = g.comp β := by
    apply IsLocalization.algHom_ext p.primeCompl
    apply Polynomial.algHom_ext
    change α (l₂ (algebraMap (Polynomial k) A Polynomial.X)) =
      g (β (algebraMap (Polynomial k) A Polynomial.X))
    simp [l₂, α, β, ev₂, ← IsScalarTower.algebraMap_apply, RatFunc.algebraMap_X, hb]
  have h₃ : r.comp l₁ = r.comp l₂ := by
    apply IsLocalization.algHom_ext p.primeCompl
    apply Polynomial.algHom_ext
    change r (l₁ (algebraMap (Polynomial k) A Polynomial.X)) =
      r (l₂ (algebraMap (Polynomial k) A Polynomial.X))
    simpa [r, l₁, l₂, ev₁, ev₂] using heq
  obtain ⟨y, hy⟩ := exists_valuative_extension (A := A) G x
  refine ⟨affineOverMap l₁ ≫ y, affineOverMap l₂ ≫ y, ?_, ?_, ?_⟩
  · rw [← Category.assoc, ← affineOverMap_comp, h₁,
      affineOverMap_comp, Category.assoc, hy]
  · rw [← Category.assoc, ← affineOverMap_comp, h₂,
      affineOverMap_comp, Category.assoc, hy]
  · rw [← Category.assoc, ← Category.assoc, ← affineOverMap_comp, ← affineOverMap_comp, h₃]

private noncomputable def ratAt {k E : Type u} [Field k] [Field E] [Algebra k E]
    (v : E) (hv : Transcendental k v) : RatFunc k →ₐ[k] E :=
  (IntermediateField.adjoin k ({v} : Set E)).val.comp
    (RatFunc.algEquivOfTranscendental v hv).toAlgHom

@[simp]
private theorem ratAt_X {k E : Type u} [Field k] [Field E] [Algebra k E]
    (v : E) (hv : Transcendental k v) : ratAt v hv RatFunc.X = v :=
  RatFunc.algEquivOfTranscendental_X v hv

private theorem residue_eq_zero_of_nonunit {E : Type u} [Field E]
    (V : ValuationSubring E) (a : V) (ha : (a : E) ∈ V.nonunits) :
    IsLocalRing.residue V a = 0 :=
  (IsLocalRing.residue_eq_zero_iff a).mpr (ValuationSubring.coe_mem_nonunits_iff.mp ha)

private theorem valuation_difference {k E : Type u} [Field k] [Field E] [Algebra k E]
    (G : Over (Spec (.of k))) [GrpObj G] [IsProper G.hom]
    (x : affineOver k (RatFunc k) ⟶ G) (f g : RatFunc k →ₐ[k] E)
    (V : ValuationSubring E) [Algebra k V] [IsScalarTower k V E]
    (h : (g RatFunc.X - f RatFunc.X) ∈ V.nonunits ∨
      (f RatFunc.X ∉ V ∧ (g RatFunc.X - f RatFunc.X) ∈ V)) :
    ∃ d : affineOver k V ⟶ G,
      affineOverMap (IsScalarTower.toAlgHom k V E) ≫ d =
        (affineOverMap g ≫ x) / (affineOverMap f ≫ x) ∧
      affineOverMap (IsScalarTower.toAlgHom k V (IsLocalRing.ResidueField V)) ≫ d = 1 := by
  have hw : (g RatFunc.X - f RatFunc.X) ∈ V :=
    h.elim (fun h₀ ↦ V.nonunits_subset h₀) And.right
  have hp :
      ∃ z w : affineOver k V ⟶ G,
        affineOverMap (IsScalarTower.toAlgHom k V E) ≫ z = affineOverMap f ≫ x ∧
        affineOverMap (IsScalarTower.toAlgHom k V E) ≫ w = affineOverMap g ≫ x ∧
        affineOverMap (IsScalarTower.toAlgHom k V (IsLocalRing.ResidueField V)) ≫ z =
          affineOverMap (IsScalarTower.toAlgHom k V (IsLocalRing.ResidueField V)) ≫ w := by
    by_cases hf : f RatFunc.X ∈ V
    · have hg : g RatFunc.X ∈ V := by simpa using add_mem hw hf
      let a : V := ⟨f RatFunc.X, hf⟩
      let b : V := ⟨g RatFunc.X, hg⟩
      refine pair_valuative_extensions G x f g V a b rfl rfl ?_
      apply Eq.symm
      apply sub_eq_zero.mp
      rw [← map_sub]
      exact residue_eq_zero_of_nonunit V (b - a) (h.resolve_right (fun h' ↦ h'.1 hf))
    · have hg : g RatFunc.X ∉ V := fun hh ↦ hf (by simpa using V.sub_mem hh hw)
      have ha' : (f RatFunc.X)⁻¹ ∈ V.nonunits := V.inv_mem_nonunits_iff.mpr (Or.inr hf)
      have hb' : (g RatFunc.X)⁻¹ ∈ V.nonunits := V.inv_mem_nonunits_iff.mpr (Or.inr hg)
      let a : V := ⟨_, V.nonunits_subset ha'⟩
      let b : V := ⟨_, V.nonunits_subset hb'⟩
      let ρ := ratAt ((RatFunc.X : RatFunc k)⁻¹)
        (fun h ↦ RatFunc.transcendental_X (IsAlgebraic.inv_iff.mp h))
      have hρ : ρ.comp ρ = AlgHom.id k (RatFunc k) := by
        apply IsLocalization.algHom_ext (nonZeroDivisors (Polynomial k))
        apply Polynomial.algHom_ext
        change ρ (ρ RatFunc.X) = RatFunc.X
        rw [show ρ RatFunc.X = RatFunc.X⁻¹ from ratAt_X _ _, map_inv₀,
          show ρ RatFunc.X = RatFunc.X⁻¹ from ratAt_X _ _, inv_inv]
      have hfun (v : RatFunc k →ₐ[k] E) : (v.comp ρ).comp ρ = v := by
        rw [AlgHom.comp_assoc, hρ, AlgHom.comp_id]
      have hρX : ρ RatFunc.X = (RatFunc.X : RatFunc k)⁻¹ := ratAt_X _ _
      obtain ⟨z, w, hz, hw, hr⟩ := pair_valuative_extensions G (affineOverMap ρ ≫ x)
        (f.comp ρ) (g.comp ρ) V a b
        (by simp [a, hρX]) (by simp [b, hρX])
        ((residue_eq_zero_of_nonunit V a ha').trans (residue_eq_zero_of_nonunit V b hb').symm)
      refine ⟨z, w, ?_, ?_, hr⟩
      · rwa [← Category.assoc, ← affineOverMap_comp, hfun] at hz
      · rwa [← Category.assoc, ← affineOverMap_comp, hfun] at hw
  obtain ⟨z, w, hz, hw, he⟩ := hp
  refine ⟨w / z, ?_, ?_⟩
  · rw [GrpObj.comp_div, hz, hw]
  · rw [GrpObj.comp_div, he, div_self']

private theorem exists_valuation_containing_pole {k : Type u} [Field k]
    (c : RatFunc (RatFunc k)) (hc : Transcendental (RatFunc k) c) :
    ∃ V : ValuationSubring (RatFunc (RatFunc k)),
      (∀ a : k, algebraMap k (RatFunc (RatFunc k)) a ∈ V) ∧
      algebraMap (RatFunc k) (RatFunc (RatFunc k)) RatFunc.X ∈ V.nonunits ∧ c ∉ V := by
  classical
  let K := RatFunc k
  let L := RatFunc K
  let j : Polynomial (Polynomial k) →+* L :=
    (Polynomial.aeval (c⁻¹)).toRingHom.comp (Polynomial.mapRingHom (algebraMap (Polynomial k) K))
  have hj : Function.Injective j :=
    (transcendental_iff_injective.mp
      (show Transcendental K c⁻¹ from fun h ↦ hc (IsAlgebraic.inv_iff.mp h))).comp
      (Polynomial.map_injective _ (IsFractionRing.injective (Polynomial k) K))
  let e : Polynomial (Polynomial k) ≃+* j.range :=
    RingEquiv.ofBijective j.rangeRestrict
      ⟨fun _ _ h ↦ hj (congrArg Subtype.val h), j.rangeRestrict_surjective⟩
  let o : Polynomial (Polynomial k) →+* k :=
    (Polynomial.evalRingHom (0 : k)).comp (Polynomial.evalRingHom (0 : Polynomial k))
  let I := RingHom.ker (o.comp e.symm.toRingHom)
  obtain ⟨V, hV, hI⟩ := I.image_subset_nonunits_valuationSubring (RingHom.ker_ne_top _)
  have he (p : Polynomial (Polynomial k)) (hp : o p = 0) : j p ∈ V.nonunits := by
    refine hI ⟨e p, ?_, rfl⟩
    change o (e.symm (e p)) = 0
    rw [e.symm_apply_apply, hp]
  have hjC (p : Polynomial k) :
      j (Polynomial.C p) = algebraMap K L (algebraMap (Polynomial k) K p) := by
    change (Polynomial.aeval (R := K) c⁻¹) ((Polynomial.C p).map (algebraMap (Polynomial k) K)) = _
    rw [Polynomial.map_C, Polynomial.aeval_C]
  refine ⟨V, fun a ↦ hV ?_, ?_, ?_⟩
  · refine ⟨Polynomial.C (Polynomial.C a), ?_⟩
    rw [hjC]
    change algebraMap K L (algebraMap (Polynomial k) K (algebraMap k (Polynomial k) a)) =
      algebraMap k L a
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  · have hh := he (Polynomial.C Polynomial.X) (by simp [o])
    rwa [hjC, show algebraMap (Polynomial k) K Polynomial.X = RatFunc.X from rfl] at hh
  · have hh : c⁻¹ ∈ V.nonunits := by
      simpa [j] using he Polynomial.X (by simp [o])
    exact ((V.inv_mem_nonunits_iff.mp hh).resolve_left hc.ne_zero)

private theorem transcendental_X_add {K : Type u} [Field K] (a : K) :
    Transcendental K ((RatFunc.X : RatFunc K) + algebraMap K (RatFunc K) a) := by
  apply transcendental_iff_injective.mpr
  have h : Polynomial.aeval ((RatFunc.X : RatFunc K) + algebraMap K (RatFunc K) a) =
      (Polynomial.aeval (RatFunc.X : RatFunc K)).comp (Polynomial.taylorAlgHom a) := by
    apply Polynomial.algHom_ext
    simp [Polynomial.taylor_apply]
  rw [h]
  exact (transcendental_iff_injective.mp RatFunc.transcendental_X).comp
    (Polynomial.taylor_injective a)

private theorem coordinates_at_identity {k A : Type u} [Field k] [CommRing A] [IsLocalRing A]
    [Algebra k A] {G : Over (Spec (.of k))} [GrpObj G] {B : CommRingCat.{u}}
    (i : Spec B ⟶ G.left) [IsOpenImmersion i]
    (e : B →+* k) (he : sp[e] ≫ i = (1 : affineOver k k ⟶ G).left)
    (z : affineOver k A ⟶ G)
    (hz : affineOverMap (IsScalarTower.toAlgHom k A (IsLocalRing.ResidueField A)) ≫ z = 1) :
    ∃ c : B →+* A, sp[c] ≫ i = z.left ∧
      (IsLocalRing.residue A).comp c = (algebraMap k (IsLocalRing.ResidueField A)).comp e := by
  let M := IsLocalRing.ResidueField A
  have hw : sp[IsLocalRing.residue A] ≫ z.left =
      sp[algebraMap k M] ≫ (1 : affineOver k k ⟶ G).left :=
    congrArg Over.Hom.left (hz.trans (MonObj.comp_one
      (affineOverMap (Algebra.ofId k M))).symm)
  let zL : Spec (.of A) ⟶ G.left := z.left
  let oneL : Spec (.of k) ⟶ G.left := (1 : affineOver k k ⟶ G).left
  have hclosed : zL (IsLocalRing.closedPoint A) ∈ Set.range i := by
    have hh := congrArg (fun z : Spec (.of M) ⟶ G.left ↦ z (IsLocalRing.closedPoint M)) hw
    change zL (sp[IsLocalRing.residue A] (IsLocalRing.closedPoint M)) =
      oneL (sp[algebraMap k M] (IsLocalRing.closedPoint M)) at hh
    have hr : sp[IsLocalRing.residue A] (IsLocalRing.closedPoint M) = IsLocalRing.closedPoint A := by
      have : IsLocalHom (IsLocalRing.residue A) :=
        ⟨fun a ha ↦ (IsLocalRing.residue_ne_zero_iff_isUnit a).mp (isUnit_iff_ne_zero.mp ha)⟩
      change PrimeSpectrum.comap (IsLocalRing.residue A) (IsLocalRing.closedPoint M) =
        IsLocalRing.closedPoint A
      exact IsLocalRing.comap_closedPoint (IsLocalRing.residue A)
    have hk : sp[algebraMap k M] (IsLocalRing.closedPoint M) = IsLocalRing.closedPoint k :=
      Subsingleton.elim _ _
    rw [hr, hk] at hh
    rw [hh, show oneL = sp[e] ≫ i from he.symm]
    exact ⟨sp[e] (IsLocalRing.closedPoint k), rfl⟩
  have hrange : Set.range z.left ⊆ Set.range i := by
    change Set.range zL ⊆ Set.range i
    rintro _ ⟨p, rfl⟩
    exact ((IsLocalRing.specializes_closedPoint p).map zL.continuous).mem_open
      i.isOpenEmbedding.isOpen_range hclosed
  let z' := IsOpenImmersion.lift i z.left hrange
  have hcomp : sp[(Spec.preimage z').hom] ≫ i = z.left := by
    rw [show CommRingCat.ofHom (Spec.preimage z').hom = Spec.preimage z' from rfl, Spec.map_preimage]
    exact IsOpenImmersion.lift_fac i z.left hrange
  refine ⟨(Spec.preimage z').hom, hcomp, ?_⟩
  have hmaps : sp[(IsLocalRing.residue A).comp (Spec.preimage z').hom] =
      sp[(algebraMap k M).comp e] := by
    apply (cancel_mono i).mp
    rw [CommRingCat.ofHom_comp, CommRingCat.ofHom_comp, Spec.map_comp_assoc, Spec.map_comp_assoc,
      hcomp, he, hw]
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective hmaps)

private theorem eq_of_same_chart {E : Type u} [Field E] {B : CommRingCat.{u}} {Y : Scheme.{u}}
    (i : Spec B ⟶ Y) [Mono i] {f g : B →+* E} (h : sp[f] ≫ i = sp[g] ≫ i) : f = g :=
  congrArg CommRingCat.Hom.hom (Spec.map_injective ((cancel_mono i).mp h))

private theorem ratFunc_translation_invariant {k : Type u} [Field k]
    (G : Over (Spec (.of k))) [GrpObj G] [IsProper G.hom]
    (x : affineOver k (RatFunc k) ⟶ G) :
    let K := RatFunc k
    let L := RatFunc K
    let v : L := RatFunc.X
    let w : L := algebraMap K L RatFunc.X
    let hv : Transcendental k v := fun h ↦ RatFunc.transcendental_X (h.tower_top K)
    let hvw : Transcendental k (v + w) := fun h ↦ transcendental_X_add RatFunc.X (h.tower_top K)
    affineOverMap (ratAt (v + w) hvw) ≫ x = affineOverMap (ratAt v hv) ≫ x := by
  classical
  dsimp only
  let K := RatFunc k
  let L := RatFunc K
  let v : L := RatFunc.X
  let w : L := algebraMap K L RatFunc.X
  let hv : Transcendental k v := fun h ↦ RatFunc.transcendental_X (h.tower_top K)
  let hvw : Transcendental k (v + w) := fun h ↦ transcendental_X_add RatFunc.X (h.tower_top K)
  let f := ratAt v hv
  let g := ratAt (v + w) hvw
  let y := (affineOverMap g ≫ x) / (affineOverMap f ≫ x)
  change affineOverMap g ≫ x = affineOverMap f ≫ x
  suffices y = 1 from div_eq_one.mp this
  let one : affineOver k k ⟶ G := 1
  obtain ⟨B, i, hi, hpoint, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (U := ⊤) (x := one.left (IsLocalRing.closedPoint k)) (by trivial)
  let : IsOpenImmersion i := hi
  have hrange : Set.range one.left ⊆ Set.range i := by
    have : Subsingleton ↥(affineOver k k).left := inferInstanceAs (Subsingleton (Spec (.of k)))
    rintro _ ⟨p, rfl⟩
    rwa [show p = IsLocalRing.closedPoint k from Subsingleton.elim _ _]
  let one' := IsOpenImmersion.lift i one.left hrange
  let e := (Spec.preimage one').hom
  have he : sp[e] ≫ i = one.left := by
    rw [show CommRingCat.ofHom e = Spec.preimage one' from rfl, Spec.map_preimage]
    exact IsOpenImmersion.lift_fac i one.left hrange
  let P := TauCeti.Place.infty K
  let V := P.integers
  let : Algebra k V := ((algebraMap K V).comp (algebraMap k K)).toAlgebra
  have : IsScalarTower k V L := IsScalarTower.of_algebraMap_eq fun a ↦
    (IsScalarTower.algebraMap_apply k K L a).trans
      (IsScalarTower.algebraMap_apply K V L (algebraMap k K a))
  have hvV : v ∉ V := by
    intro h
    have hlt : P.valuation v⁻¹ < 1 := TauCeti.Place.isUniformizer_infty.val_lt_one
    have hle := P.mem_integers_iff.mp h
    exact (not_lt_of_ge hle) ((P.valuation.one_lt_val_iff RatFunc.X_ne_zero).mpr hlt)
  obtain ⟨d, hd, hd0⟩ := valuation_difference G x f g V (Or.inr (by
    simp only [f, g, ratAt_X, add_sub_cancel_left]
    exact ⟨hvV, P.algebraMap_mem_integers _⟩))
  obtain ⟨m, hm, hm0⟩ := coordinates_at_identity i e he d hd0
  let c : B →+* L := (algebraMap V L).comp m
  have hc : sp[c] ≫ i = y.left := by
    rw [show c = (algebraMap V L).comp m from rfl, CommRingCat.ofHom_comp, Spec.map_comp_assoc, hm]
    exact congrArg Over.Hom.left hd
  have hcoords (s : B) : c s = algebraMap k L (e s) := by
    let δ := c s - algebraMap k L (e s)
    suffices δ = 0 from sub_eq_zero.mp this
    by_cases hδ : IsAlgebraic K δ
    · obtain ⟨a, ha⟩ := (TauCeti.isIntegrallyClosedIn_iff_forall_isAlgebraic.mp
          (TauCeti.isIntegrallyClosedIn_ratFunc (k := K))) δ hδ
      have ha' : m s - algebraMap k V (e s) = algebraMap K V a := by
        apply IsFractionRing.injective V L
        rw [map_sub, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
        exact ha.symm
      have hres := congrArg (IsLocalRing.residue V) ha'
      rw [map_sub, show IsLocalRing.residue V (m s) =
          algebraMap k (IsLocalRing.ResidueField V) (e s) from RingHom.congr_fun hm0 s] at hres
      change algebraMap k (IsLocalRing.ResidueField V) (e s) -
        algebraMap V (IsLocalRing.ResidueField V) (algebraMap k V (e s)) =
        algebraMap V (IsLocalRing.ResidueField V) (algebraMap K V a) at hres
      rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, sub_self] at hres
      have ha0 : a = 0 := (algebraMap K (IsLocalRing.ResidueField V)).injective
        (hres.symm.trans (map_zero _).symm)
      rw [← ha, ha0, map_zero]
    · obtain ⟨W, hWk, hWw, hWδ⟩ := exists_valuation_containing_pole δ hδ
      let : Algebra k W := ((algebraMap k L).codRestrict W.toSubring hWk).toAlgebra
      have : IsScalarTower k W L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
      change w ∈ W.nonunits at hWw
      obtain ⟨d', hd', hd'0⟩ := valuation_difference G x f g W (Or.inl (by
        simpa only [f, g, ratAt_X, add_sub_cancel_left] using hWw))
      obtain ⟨m', hm', -⟩ := coordinates_at_identity i e he d' hd'0
      have hh : sp[(algebraMap W L).comp m'] ≫ i = y.left := by
        rw [CommRingCat.ofHom_comp, Spec.map_comp_assoc, hm']
        exact congrArg Over.Hom.left hd'
      have hmc := eq_of_same_chart i (hc.trans hh.symm)
      have hcs : c s ∈ W := by
        rw [RingHom.congr_fun hmc s]
        exact (m' s).2
      have hdmem : δ ∈ W := W.sub_mem hcs (hWk _)
      exact (hWδ hdmem).elim
  have hce : c = (algebraMap k L).comp e := RingHom.ext hcoords
  apply Over.OverMorphism.ext
  rw [← hc, hce, CommRingCat.ofHom_comp, Spec.map_comp_assoc, he]
  exact congrArg Over.Hom.left (MonObj.comp_one (affineOverMap (Algebra.ofId k L)))

private theorem constant_of_shift_eq {k : Type u} [Field k] (c : RatFunc k) :
    let K := RatFunc k
    let L := RatFunc K
    let v : L := RatFunc.X
    let w : L := algebraMap K L RatFunc.X
    let hv : Transcendental k v := fun h ↦ RatFunc.transcendental_X (h.tower_top K)
    let hvw : Transcendental k (v + w) := fun h ↦ transcendental_X_add RatFunc.X (h.tower_top K)
    ratAt (v + w) hvw c = ratAt v hv c → ∃ a : k, algebraMap k K a = c := by
  classical
  intro K L v w hv hvw h
  let f := ratAt v hv
  let g := ratAt (v + w) hvw
  let b := algebraMap (Polynomial k) K
  let b' := algebraMap (Polynomial K) L
  let polyMap := Polynomial.mapRingHom (algebraMap k K)
  let shift := (Polynomial.taylorAlgHom (RatFunc.X : K)).toRingHom
  have hbC (a : k) : b (Polynomial.C a) = algebraMap k K a := rfl
  have hbX : b Polynomial.X = RatFunc.X := rfl
  have hb'C (a : K) : b' (Polynomial.C a) = algebraMap K L a := rfl
  have hb'X : b' Polynomial.X = v := rfl
  have hpC (a : k) : polyMap (Polynomial.C a) = Polynomial.C (algebraMap k K a) :=
    Polynomial.map_C _
  have hpX : polyMap Polynomial.X = Polynomial.X := Polynomial.map_X _
  have hsC (a : K) : shift (Polynomial.C a) = Polynomial.C a := Polynomial.taylor_C _ _
  have hsX : shift Polynomial.X = Polynomial.X + Polynomial.C (RatFunc.X : K) :=
    Polynomial.taylor_X _
  have hf : f.toRingHom.comp b = b'.comp polyMap := by
    apply Polynomial.ringHom_ext
    · intro a
      change f (b (Polynomial.C a)) = b' (polyMap (Polynomial.C a))
      rw [hbC, hpC, f.commutes, hb'C, ← IsScalarTower.algebraMap_apply]
    · change f (b Polynomial.X) = b' (polyMap Polynomial.X)
      rw [hbX, hpX, hb'X]
      exact ratAt_X _ _
  have hg : g.toRingHom.comp b = b'.comp (shift.comp polyMap) := by
    apply Polynomial.ringHom_ext
    · intro a
      change g (b (Polynomial.C a)) = b' (shift (polyMap (Polynomial.C a)))
      rw [hbC, hpC, hsC, g.commutes, hb'C, ← IsScalarTower.algebraMap_apply]
    · change g (b Polynomial.X) = b' (shift (polyMap Polynomial.X))
      rw [hbX, hpX, hsX, map_add, hb'X, hb'C]
      exact ratAt_X _ _
  have hb (p : Polynomial k) : f (b p) = b' (polyMap p) := RingHom.congr_fun hf p
  have hb' (p : Polynomial k) : g (b p) = b' (shift (polyMap p)) := RingHom.congr_fun hg p
  change g c = f c at h
  rw [← c.num_div_denom, map_div₀, map_div₀, hb, hb, hb', hb'] at h
  have hpoly : Function.Injective polyMap :=
    Polynomial.map_injective _ (algebraMap k K).injective
  have hshift : Function.Injective shift := Polynomial.taylor_injective _
  have hb'inj : Function.Injective b' := IsFractionRing.injective _ _
  have hq : b' (polyMap c.denom) ≠ 0 := by
    simpa only [map_zero] using hb'inj.ne (hpoly.ne c.denom_ne_zero)
  have hq' : b' (shift (polyMap c.denom)) ≠ 0 := by
    simpa only [map_zero] using hb'inj.ne (hshift.ne (hpoly.ne c.denom_ne_zero))
  have h₀ : shift (polyMap c.num) * polyMap c.denom = polyMap c.num * shift (polyMap c.denom) :=
    (IsFractionRing.injective (Polynomial K) L) (by
      simpa only [map_mul] using (div_eq_div_iff hq' hq).mp h)
  have hm (p : Polynomial k) : (polyMap p).eval 0 = algebraMap k K (p.eval 0) := by
    simpa [polyMap] using Polynomial.eval_map_apply (p := p) (algebraMap k K) 0
  have ht (p : Polynomial k) : (shift (polyMap p)).eval 0 = b p := by
    change (Polynomial.taylor (RatFunc.X : K) (p.map (algebraMap k K))).eval 0 = b p
    rw [Polynomial.taylor_eval, zero_add, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact RatFunc.aeval_X_left_eq_algebraMap p
  have h₁ := congrArg (Polynomial.evalRingHom (0 : K)) h₀
  change (Polynomial.evalRingHom (0 : K)) (_ * _) = _ at h₁
  rw [map_mul, map_mul] at h₁
  change (shift (polyMap c.num)).eval 0 * (polyMap c.denom).eval 0 =
    (polyMap c.num).eval 0 * (shift (polyMap c.denom)).eval 0 at h₁
  rw [ht, hm, hm, ht] at h₁
  have hq0 : c.denom.eval 0 ≠ 0 := by
    intro hq0
    rw [hq0, map_zero, mul_zero] at h₁
    have hbq : b c.denom ≠ 0 := by
      have hh := (IsFractionRing.injective (Polynomial k) K).ne c.denom_ne_zero
      simpa only [map_zero, b] using hh
    have hnum := (mul_eq_zero.mp h₁.symm).resolve_right hbq
    have hnum0 : c.num.eval 0 = 0 := (algebraMap k K).injective
      (hnum.trans (map_zero _).symm)
    obtain ⟨r, s, hcop⟩ := c.isCoprime_num_denom
    have hh := congrArg (Polynomial.evalRingHom (0 : k)) hcop
    simp [hnum0, hq0] at hh
  refine ⟨c.num.eval 0 / c.denom.eval 0, ?_⟩
  rw [map_div₀]
  have hq0' : algebraMap k K (Polynomial.eval 0 c.denom) ≠ 0 := by
    simpa only [map_zero] using (algebraMap k K).injective.ne hq0
  have hbq : b c.denom ≠ 0 := by
    simpa only [map_zero, b] using (IsFractionRing.injective (Polynomial k) K).ne c.denom_ne_zero
  exact ((div_eq_div_iff hq0' hbq).mpr h₁.symm).trans c.num_div_denom

private theorem ratFunc_point_constant {k : Type u} [Field k]
    (G : Over (Spec (.of k))) [GrpObj G] [IsProper G.hom]
    (x : affineOver k (RatFunc k) ⟶ G) :
    ∃ z : Spec (.of k) ⟶ G.left, sp[algebraMap k (RatFunc k)] ≫ z = x.left := by
  classical
  let K := RatFunc k
  let L := RatFunc K
  let v : L := RatFunc.X
  let w : L := algebraMap K L RatFunc.X
  let hv : Transcendental k v := fun h ↦ RatFunc.transcendental_X (h.tower_top K)
  let hvw : Transcendental k (v + w) := fun h ↦ transcendental_X_add RatFunc.X (h.tower_top K)
  let f := ratAt v hv
  let g := ratAt (v + w) hvw
  obtain ⟨B, i, hi, hpoint, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (U := ⊤) (x := x.left (IsLocalRing.closedPoint K)) (by trivial)
  let : IsOpenImmersion i := hi
  have hrange : Set.range x.left ⊆ Set.range i := by
    have : Subsingleton ↥(affineOver k K).left := inferInstanceAs (Subsingleton (Spec (.of K)))
    rintro _ ⟨p, rfl⟩
    rwa [show p = IsLocalRing.closedPoint K from Subsingleton.elim _ _]
  let x' := IsOpenImmersion.lift i x.left hrange
  let a := (Spec.preimage x').hom
  have ha : sp[a] ≫ i = x.left := by
    rw [show CommRingCat.ofHom a = Spec.preimage x' from rfl, Spec.map_preimage]
    exact IsOpenImmersion.lift_fac i x.left hrange
  have hmaps : g.toRingHom.comp a = f.toRingHom.comp a := by
    apply eq_of_same_chart i
    rw [CommRingCat.ofHom_comp, CommRingCat.ofHom_comp, Spec.map_comp_assoc, Spec.map_comp_assoc, ha]
    exact congrArg Over.Hom.left (ratFunc_translation_invariant G x)
  let i₀ := algebraMap k K
  have hmem (s : B) : a s ∈ i₀.range :=
    constant_of_shift_eq (a s) (RingHom.congr_fun hmaps s)
  let e : k ≃+* i₀.range := RingEquiv.ofBijective i₀.rangeRestrict
    ⟨fun _ _ h ↦ i₀.injective (congrArg Subtype.val h), i₀.rangeRestrict_surjective⟩
  let z := e.symm.toRingHom.comp (a.codRestrict i₀.range hmem)
  have hz : i₀.comp z = a :=
    RingHom.ext fun s ↦ congrArg Subtype.val (e.apply_symm_apply (a.codRestrict i₀.range hmem s))
  refine ⟨sp[z] ≫ i, ?_⟩
  rw [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, hz, ha]

/-- Points of a proper group scheme over a rational function field are constant. -/
theorem exists_constant_of_rational {k F : Type u} [Field k] [Field F] [Algebra k F]
    (t : F) (ht : Transcendental k t) (hgen : IntermediateField.adjoin k ({t} : Set F) = ⊤)
    (G : Over (Spec (.of k))) [GrpObj G] [IsCommMonObj G] [IsProper G.hom]
    (x : Spec (.of F) ⟶ G.left) (hx : x ≫ G.hom = sp[algebraMap k F]) :
    ∃ z : Spec (.of k) ⟶ G.left, sp[algebraMap k F] ≫ z = x := by
  let e := (RatFunc.algEquivOfTranscendental t ht).trans
    ((IntermediateField.equivOfEq hgen).trans IntermediateField.topEquiv)
  let w : affineOver k F ⟶ G := Over.homMk x hx
  obtain ⟨z, hz⟩ := ratFunc_point_constant G (affineOverMap e.symm.toAlgHom ≫ w)
  refine ⟨z, ?_⟩
  have hce : (CommRingCat.ofHom (algebraMap k (RatFunc k))) ≫
      CommRingCat.ofHom e.toAlgHom.toRingHom = CommRingCat.ofHom (algebraMap k F) :=
    CommRingCat.hom_ext e.toAlgHom.comp_algebraMap
  have hid : (CommRingCat.ofHom e.symm.toAlgHom.toRingHom) ≫
      CommRingCat.ofHom e.toAlgHom.toRingHom = 𝟙 _ := by
    apply CommRingCat.hom_ext
    exact RingHom.ext fun y ↦ e.apply_symm_apply y
  rw [← hce, Spec.map_comp_assoc, hz]
  change sp[e.toAlgHom.toRingHom] ≫ sp[e.symm.toAlgHom.toRingHom] ≫ x = x
  rw [← Spec.map_comp_assoc, hid, Spec.map_id, Category.id_comp]

end

end SectionConjecture.SectionExtension
