import SectionConjecture.PartI.PointKummer
import SectionConjecture.PartI.AbelCart
import SectionConjecture.PartI.ConstantCentre
import SectionConjecture.PartI.ConstantGenus
import SectionConjecture.Curves.GenusComparison
import SectionConjecture.Curves.Hurwitz
import TauCeti.AlgebraicGeometry.RationalPoint.Basic
import SectionConjecture.Standard.CurveModel

/-!
# Detecting a rational place by a based Abel map

In draft §8, Lemma 8.2 (`lem:graph`), a single rational point gives an abelian
test. We construct an Abel map that separates points over every extension and
show that the zero fiber can be tested using the domain of a maximal residue map.
-/

namespace SectionConjecture.SmoothProjCurve

open AlgebraicGeometry CategoryTheory Limits
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods
open OAI.AlgebraicGeometry.FunctionFieldBSD OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore
open SectionConjecture.PicBaseChange
open scoped TensorProduct CategoryTheory.MonObj

noncomputable section

private theorem coheight_eq_one_of_section {K : Type} [Field K] (X : SmoothProjCurve K)
    [IsIntegral X.toOver.left] {p : Sp K ⟶ X.toOver.left}
    (hp : p ≫ X.toOver.hom = 𝟙 _) : Order.coheight (p (⊥ : PrimeSpectrum K)) = 1 := by
  let x := p (⊥ : PrimeSpectrum K)
  have hxcl : IsClosed ({x} : Set X.toOver.left) :=
    (congrArg (fun z : PrimeSpectrum K ↦ IsClosed ({p z} : Set X.toOver.left))
      (Subsingleton.elim _ _)).mp (TauCeti.AlgebraicGeometry.isClosed_singleton_of_section hp)
  have hle : Order.coheight x ≤ 1 := by
    exact_mod_cast (TauCeti.coheight_le_topologicalKrullDim x).trans X.dim_eq_one.le
  refine le_antisymm hle (Order.one_le_iff_ne_zero.mpr fun hzero ↦ ?_)
  have hs : genericPoint X.toOver.left ⤳ x := genericPoint_specializes x
  have hxg : x = genericPoint X.toOver.left :=
    (Specializes.antisymm ((Order.coheight_eq_zero.mp hzero) hs) hs).eq
  have hxy (y : X.toOver.left) : y = x := by
    have h : x ⤳ y := hxg ▸ genericPoint_specializes y
    exact Set.mem_singleton_iff.mp (h.mem_closed hxcl (Set.mem_singleton x))
  exact (not_le_of_gt zero_lt_one) (X.dim_eq_one ▸
    (show topologicalKrullDim X.toOver.left ≤ 0 by
      rw [TauCeti.topologicalKrullDim_eq_iSup_coheight]
      exact iSup_le fun y ↦ by rw [hxy y, hzero]; exact le_rfl))

private def rationalDivisor {K : Type} [Field K] (X : SmoothProjCurve K)
    [IsIntegral X.toOver.left] {p : Sp K ⟶ X.toOver.left}
    (hp : p ≫ X.toOver.hom = 𝟙 _) : X.toSFT.X.PrimeDiv :=
  ⟨p (⊥ : PrimeSpectrum K), coheight_eq_one_of_section X hp⟩

/-- A rational point of a smooth projective curve is the support of a prime divisor. -/
theorem exists_primeDiv_of_section {K : Type} [Field K] (X : SmoothProjCurve K)
    [IsIntegral X.toOver.left] {p : Sp K ⟶ X.toOver.left}
    (hp : p ≫ X.toOver.hom = 𝟙 _) :
    ∃ v : X.toSFT.X.PrimeDiv, v.val = p (⊥ : PrimeSpectrum K) :=
  ⟨rationalDivisor X hp, rfl⟩

set_option maxHeartbeats 400000 in
/-- The Abel comparison for draft §8 (`lem:graph`): a single Abel morphism
based at the rational point `q` separates points after every extension of the
constant field of a positive-genus curve. -/
theorem exists_abel_injective {K E : Type} [Field K] [CharZero K] [Field E] [Algebra K E]
    (hE : IsCurveFunctionField K E) (hg : genus K E ≠ 0)
    (X : SmoothProjCurve K) (η₀ : SAV.spec K E ⟶ X.toOver)
    (hflat : Flat η₀.left) (hmono : Mono η₀.left) (q : SAV.spec K K ⟶ X.toOver) :
    ∃ (A : SAV.AbVar K) (a : X.toOver ⟶ A.sch),
      Additive.ofMul (q ≫ a) = (0 : A.Point K) ∧
      ∀ (C : Type) [Field C] [Algebra K C],
        Function.Injective (fun y : SAV.spec K C ⟶ X.toOver ↦
          (Additive.ofMul (y ≫ a) : A.Point C)) := by
  classical
  have : IsIntegral X.toOver.left :=
    GeometricallyIntegral.isIntegral_of_subsingleton X.toOver.hom
  let q₀ : star K ⟶ X.toSFT := ⟨q.left, by simp [SAV.spec]⟩
  have hrdim (x : X.toSFT.X) : X.toSFT.π.rdim x = 1 := by
    exact_mod_cast (X.toOver.hom.rdim_eq_dim x).trans X.dim_eq_one
  have : IsProjective X.toSFT.π := by
    have : ConnectedSpace (X.toSFT.π.fiber (IsLocalRing.closedPoint K)) :=
      GeometricallyConnected.geometrically_connectedSpace _ _ _ (.of_hasPullback _ _)
    have : SmoothOfRelativeDimension 1 X.toSFT.π :=
      Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mpr ⟨X.smooth, hrdim⟩
    exact PeriodRelations.Proper.Curve.projective X.toSFT.π q₀.hom q₀.over
  obtain ⟨J, M, hp, hc, r⟩ := Picard.exists_rep X.toSFT q₀
  obtain ⟨ψ, hψ⟩ := exists_onField_abel_cart q₀ hrdim r
  let A := picardAbVar K J hp hc
  let : GrpObj J.over := J.overGrp
  let a : X.toOver ⟶ A.sch := Over.homMk ψ.left (Over.w ψ)
  have : IsProper J.alg.π := hp.isProper
  have : GeometricallyConnected J.alg.π := hc
  have heval {C : Type} [Field C] [Algebra K C] (y : SAV.spec K C ⟶ X.toOver) :
      (Sec.pushOver (E := J) (s := (SAV.spec K C).hom)).symm
          (Additive.ofMul (y ≫ a) : A.Point C) =
        (secOver J (Over.mk (SAV.spec K C).hom)).symm (y ≫ ψ) := by
    apply (secOver J (Over.mk (SAV.spec K C).hom)).eq_symm_apply.mpr
    exact Over.OverMorphism.ext rfl
  refine ⟨A, a, ?_, ?_⟩
  · have : AlgebraicGeometry.IsNoetherian X.toOver.left := X.toOver.hom.noetherian_dom
    let reg (z : X.toSFT.X) : IsRegularLocalRing (X.toSFT.X.Os z) :=
      (X.toOver.hom.smoothAt z).isRegularLocalRing
    let i := (SAV.spec K K).hom
    have hi : i = 𝟙 _ := by simp [i, SAV.spec]
    let c : SFT.Cart i X.toSFT X.toSFT := (SFT.Cart.id X.toSFT).cast hi.symm
    have hq : q₀.hom ≫ c.hom = i ≫ q₀.hom := by
      change q₀.hom ≫ 𝟙 _ = i ≫ q₀.hom
      rw [hi, Category.comp_id, Category.id_comp]
    have hl : (cartLift c q).hom = q₀.hom :=
      c.pb.hom_ext ((c.pb.lift_fst ..).trans (Category.comp_id _).symm)
        ((c.pb.lift_snd ..).trans q₀.over.symm)
    let Q := rationalDivisor X q₀.over
    let j := (r.onField c).comp
      (Sec.pushOver (E := J) (s := i)).symm.toAddMonoidHom
    apply ((r.onField_injective c).comp (Sec.pushOver (E := J) (s := i)).symm.injective)
    change j _ = j 0
    rw [map_zero]
    change r.onField c ((Sec.pushOver (E := J) (s := i)).symm _) = _
    rw [heval, hψ c reg q q₀ hq Q Q (by rw [hl]; rfl) rfl, sub_self, map_zero]
  · intro C _ _ y z hyz
    have : CharZero C := charZero_of_injective_algebraMap (algebraMap K C).injective
    have : IsDomain (C ⊗[K] E) := ConstantExtension.tensor_domain C hE
    let D := FractionRing (C ⊗[K] E)
    have hD : IsCurveFunctionField C D := ConstantExtension.curve hE D
    have hgD : genus C D ≠ 0 := (ConstantExtension.genus_eq hE hD).symm ▸ hg
    let Y := X.baseChangeModel C
    let i := (SAV.spec K C).hom
    let c : SFT.Cart i Y.toSFT X.toSFT := X.toSFT.cart i
    have : IsIntegral Y.toOver.left :=
      GeometricallyIntegral.isIntegral_of_subsingleton Y.toOver.hom
    have : AlgebraicGeometry.IsNoetherian Y.toOver.left := Y.toOver.hom.noetherian_dom
    let reg (x : Y.toSFT.X) : IsRegularLocalRing (Y.toSFT.X.Os x) :=
      (Y.toOver.hom.smoothAt x).isRegularLocalRing
    let ζ : SAV.spec C D ⟶ Y.toOver := ConstantExtension.tensorGenericPoint (k := C) η₀
    obtain ⟨e, t, he, ht, _⟩ := Y.exists_model_places ζ
      (ConstantExtension.tensorGenericPoint_flat η₀ hflat)
      (ConstantExtension.tensorGenericPoint_mono η₀ hmono)
    let Q := rationalDivisor Y (cartBase c q₀).over
    let P := rationalDivisor Y (cartLift c y).over
    let R := rationalDivisor Y (cartLift c z).over
    have hval (v : SAV.spec K C ⟶ X.toOver) :
        r.onField c ((secOver J (Over.mk i)).symm (v ≫ ψ)) =
          Scheme.WeilDiv.toPic reg
            (Finsupp.single (rationalDivisor Y (cartLift c v).over) 1 - Finsupp.single Q 1) :=
      hψ c reg v (cartBase c q₀) (cartBase_hom c q₀) _ _ rfl rfl
    have hh := congrArg (fun x : A.Point C ↦
      r.onField c ((Sec.pushOver (E := J) (s := i)).symm x)) hyz
    rw [heval, heval, hval y, hval z, map_sub, map_sub, sub_left_inj] at hh
    have hdX : Order.krullDim X.toSFT.X = 1 := by
      rw [← Scheme.topologicalKrullDim_eq]
      exact X.dim_eq_one
    have hdY : Order.krullDim Y.toSFT.X ≤ 1 := by
      rw [← Scheme.topologicalKrullDim_eq]
      exact Y.dim_eq_one.le
    have : Algebra.EssFiniteType C D := IntermediateField.fg_top_iff.mp hD.fg
    have hD' : TauCeti.IsFunctionField C D :=
      TauCeti.isFunctionField_iff_trdeg_eq_one.mpr hD.trdeg_eq_one
    let es := Place.tauCetiEquiv (AlgEquiv.refl : D ≃ₐ[C] D)
    let e' := es.symm.trans e
    have he' (T : TauCeti.Place C D) : T.degree = Y.toSFT.π.residueDegree (e' T).val := by
      obtain ⟨U, rfl⟩ := es.surjective T
      rw [show e' (es U) = e U from congrArg e (es.symm_apply_apply U)]
      exact (Place.degree_tauCetiEquiv AlgEquiv.refl U).trans (he U)
    have ht' (T : TauCeti.Place C D) (f : D) (hf : f ≠ 0) :
        T.ord f = Y.toSFT.X.ord (t f) (e' T).val := by
      obtain ⟨U, rfl⟩ := es.surjective T
      rw [show e' (es U) = e U from congrArg e (es.symm_apply_apply U)]
      exact (Place.ord_tauCetiEquiv AlgEquiv.refl U f).trans (ht U f hf)
    obtain ⟨α, hα, hker, _⟩ := geometric_divisor_classes (s := ⟨i⟩) hD' r hdX c
      reg hdY e' t he' ht'
    let U := e.symm P
    let V := e.symm R
    have hU : e' (es U) = P := (congrArg e (es.symm_apply_apply U)).trans (e.apply_symm_apply P)
    have hV : e' (es V) = R := (congrArg e (es.symm_apply_apply V)).trans (e.apply_symm_apply R)
    have hzero : α (Finsupp.single (es U) 1 - Finsupp.single (es V) 1) = 0 := by
      rw [map_sub, hα, hα, hU, hV]
      exact sub_eq_zero.mpr hh
    obtain ⟨f, hf⟩ := hker _ hzero
    have hVr : V.IsRational := by
      change V.degree = 1
      rw [he, e.apply_symm_apply R]
      exact TauCeti.AlgebraicGeometry.residueDegree_eq_one_of_section (cartLift c z).over _
    have hUV : U = V := by
      refine Place.eq_of_principal_difference hD hgD hVr (u := f) fun T ↦ ?_
      rw [← Place.ord_tauCetiEquiv (AlgEquiv.refl : D ≃ₐ[C] D)]
      change (es T).ord (f : D) = _
      rw [← TauCeti.Divisor.coeff_principal hD' f, hf]
      change ((Finsupp.single (es U) 1 - Finsupp.single (es V) 1 : TauCeti.Divisor C D)
        (es T)) = _
      simp only [Finsupp.sub_apply, Finsupp.single_apply, es.injective.eq_iff,
        eq_comm (a := U), eq_comm (a := V)]
    have hPR : P = R := (e.apply_symm_apply P).symm.trans
      ((congrArg e hUV).trans (e.apply_symm_apply R))
    have hcent : (cartLift c y).hom (⊥ : PrimeSpectrum C) =
        (cartLift c z).hom (⊥ : PrimeSpectrum C) := congrArg Subtype.val hPR
    let y' : SAV.spec C C ⟶ Y.toOver :=
      Over.homMk (cartLift c y).hom (by simpa [SAV.spec] using (cartLift c y).over)
    let z' : SAV.spec C C ⟶ Y.toOver :=
      Over.homMk (cartLift c z).hom (by simpa [SAV.spec] using (cartLift c z).over)
    have hclosed : IsLocalRing.closedPoint C = (⊥ : PrimeSpectrum C) := Subsingleton.elim _ _
    have hp : y' = z' := ConstantExtension.eq_of_same_centre (hclosed.symm ▸ hcent)
    apply Over.OverMorphism.ext
    exact (c.pb.lift_fst ..).symm.trans
      ((congrArg (fun p : SAV.spec C C ⟶ Y.toOver ↦ p.left ≫ c.hom) hp).trans (c.pb.lift_fst ..))

/-- The origin of the Abel morphism is the prescribed rational place and the
morphism separates geometric points over all algebraically closed extensions. -/
theorem exists_pointed_abel_injective {L E : Type} [Field L] [NumberField L]
    [Field E] [Algebra L E] (hE : IsCurveFunctionField L E) (hg : 2 ≤ genus L E)
    (X : SmoothProjCurve L) (η₀ : SAV.spec L E ⟶ X.toOver)
    (hflat : Flat η₀.left) (hmono : Mono η₀.left) {P : Place L E} (hP : P.IsRational) :
    ∃ (A : SAV.AbVar L) (a : X.toOver ⟶ A.sch),
      Additive.ofMul (PointKummer.centre η₀ hP ≫ a) = (0 : A.Point L) ∧
      ∀ (C : Type) [Field C] [Algebra L C] [IsAlgClosed C],
        Function.Injective (fun y : SAV.spec L C ⟶ X.toOver ↦
          (Additive.ofMul (y ≫ a) : A.Point C)) := by
  obtain ⟨A, a, hq, ha⟩ := X.exists_abel_injective hE (by omega) η₀ hflat hmono
    (PointKummer.centre η₀ hP)
  exact ⟨A, a, hq, fun C _ _ _ ↦ ha C⟩

end
end SectionConjecture.SmoothProjCurve

open AlgebraicGeometry CategoryTheory IsLocalRing
open SAV (spec specMap)
open scoped CategoryTheory.MonObj

namespace SectionConjecture.PointKummer

noncomputable section

/-- A point over an extension is the base change of a rational point
as soon as they have the same underlying point on the base scheme. -/
theorem eq_baseChange_of_same_centre {k C : Type} [Field k] [Field C] [Algebra k C]
    {Y : Over (Spec (.of k))} (q : spec k k ⟶ Y) (y : spec k C ⟶ Y)
    (hy : y.left (closedPoint C) = q.left (closedPoint k)) :
    y = specMap (Algebra.ofId k C) ≫ q := by
  let z := q.left (closedPoint k)
  let t := Y.left.fromSpecResidueField z
  let r := Spec.map (Y.left.descResidueField (Scheme.stalkClosedPointTo q.left))
  have hr : r ≫ t = q.left :=
    Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField k Y.left q.left
  have hq : q.left ≫ Y.hom = 𝟙 (Spec (.of k)) := by simp [SAV.spec]
  have hi : IsIso (Y.left.descResidueField (Scheme.stalkClosedPointTo q.left)) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr
      (TauCeti.AlgebraicGeometry.descResidueField_bijective_of_section hq)
  have : IsIso r := by dsimp [r]; infer_instance
  have hrt : r ≫ (t ≫ Y.hom) = 𝟙 _ := by rw [← Category.assoc, hr, hq]
  have : IsIso (t ≫ Y.hom) :=
    (isIso_comp_left_iff r _).mp (hrt.symm ▸ inferInstanceAs (IsIso (𝟙 (Spec (.of k)))))
  let Factors (x : Y.left) : Prop :=
    ∃ v : Spec (.of C) ⟶ Spec (Y.left.residueField x),
      v ≫ Y.left.fromSpecResidueField x = y.left
  have hf : Factors (y.left (closedPoint C)) :=
    ⟨_, Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField C Y.left y.left⟩
  have hfac : Factors z := (congrArg Factors hy).mp hf
  obtain ⟨s, hs⟩ := hfac
  let π : Spec (.of C) ⟶ Spec (.of k) := (specMap (Algebra.ofId k C)).left
  have hπ : π ≫ r = s := by
    apply (cancel_mono (t ≫ Y.hom)).mp
    rw [Category.assoc, hrt, Category.comp_id, ← Category.assoc, hs]
    have hw : π = (spec k C).hom := by
      simpa [π, SAV.spec] using (specMap (Algebra.ofId k C)).w
    exact hw.trans y.w.symm
  apply Over.OverMorphism.ext
  change y.left = π ≫ q.left
  rw [← hr, ← Category.assoc, hπ, hs]

variable {L E : Type} [Field L] [Field E] [Algebra L E]

local instance (P : Place L E) : Algebra L P.valuationSubring :=
  ((algebraMap L E).codRestrict P.valuationSubring.toSubring
    fun k => P.mem_valuationSubring_iff.mpr (.inr (P.ord_algebraMap k).ge)).toAlgebra

local instance (P : Place L E) : IsScalarTower L P.valuationSubring E :=
  .of_algebraMap_eq fun _ => rfl

/-- The rational centre is the closed specialization of a valuative lift
over the corresponding normalized valuation ring. -/
theorem exists_centre_lift {X : SmoothProjCurve L} (η₀ : spec L E ⟶ X.toOver)
    {P : Place L E} (hP : P.IsRational) :
    ∃ (r : P.valuationSubring →ₐ[L] L) (l : spec L P.valuationSubring ⟶ X.toOver),
      specMap (IsScalarTower.toAlgHom L P.valuationSubring E) ≫ l = η₀ ∧
      centre η₀ hP = specMap r ≫ l := by
  unfold centre
  generalize_proofs
  have hr : ∃ r : P.valuationSubring →ₐ[L] L,
      ∀ u : P.valuationSubring, (u : E) - algebraMap L E (r u) ∈ P.maxSubmodule := by
    assumption
  have hl : ∃ l : spec L P.valuationSubring ⟶ X.toOver,
      specMap (IsScalarTower.toAlgHom L P.valuationSubring E) ≫ l = η₀ := by
    assumption
  exact ⟨hr.choose, hl.choose, hl.choose_spec, rfl⟩

/-- The defining valuative extension computes the reduction of a point
already given over the valuation ring. -/
theorem reduce_map_of_lift {W : ValuationSubring (Ω E)} [Algebra L W]
    [IsScalarTower L W (Ω E)] {C : Type} [Field C] [Algebra L C]
    (A : SAV.AbVar L) (r : W →ₐ[L] C) (z : A.Point W) :
    reduce A r (A.map (IsScalarTower.toAlgHom L W (Ω E)) z) = A.map r z := by
  unfold reduce
  exact congrArg (A.map r) (AddEquiv.symm_apply_apply _ z)

private theorem local_of_inverse {M C : Type} [Field M] [Field C] {V : ValuationSubring M}
    (s : V →+* C) (hs : ∀ x : V, s x ≠ 0 → (x : M)⁻¹ ∈ V) : IsLocalHom s := by
  refine ⟨fun x hx ↦ ?_⟩
  have h0 : (x : M) ≠ 0 := by
    intro he
    exact hx.ne_zero (by rw [show x = 0 from Subtype.ext he, map_zero])
  exact isUnit_iff_exists_inv.mpr
    ⟨⟨(x : M)⁻¹, hs x hx.ne_zero⟩, Subtype.ext (mul_inv_cancel₀ h0)⟩

private theorem eq_generic_of_flat {X : SmoothProjCurve L} [IsIntegral X.toOver.left]
    (η₀ : spec L E ⟶ X.toOver) (hflat : Flat η₀.left) :
    η₀.left (closedPoint E) = genericPoint X.toOver.left := by
  obtain ⟨s, _, hs⟩ :=
    Flat.generalizingMap η₀.left (genericPoint_specializes (η₀.left (closedPoint E)))
  have : Subsingleton (spec L E).left := inferInstanceAs (Subsingleton (PrimeSpectrum E))
  exact (congrArg η₀.left (Subsingleton.elim _ s)).trans hs

/-- For an Abel map whose zero detects the given rational point, reducing the
generic Abel value gives zero exactly at prolongations of that point. The
restriction of the mark to the original function field may be trivial.
Draft §8, `lem:graph`. -/
theorem reduce_eq_zero_iff_liesOver [CharZero L] {C : Type} [Field C] [Algebra L C]
    (hE : IsCurveFunctionField L E) {P : Place L E} (hP : P.IsRational)
    (X : SmoothProjCurve L) (η₀ : spec L E ⟶ X.toOver) (hflat : Flat η₀.left) (hmono : Mono η₀.left)
    (A : SAV.AbVar L) (a : X.toOver ⟶ A.sch)
    (ha : ∀ y : spec L C ⟶ X.toOver, (Additive.ofMul (y ≫ a) : A.Point C) = 0 ↔
      y = specMap (Algebra.ofId L C) ≫ centre η₀ hP)
    (W : ValuationSubring (Ω E)) [Algebra L W] [IsScalarTower L W (Ω E)]
    (r : W →ₐ[L] C) (hmax : ∀ z : W, r z ≠ 0 → (z : Ω E)⁻¹ ∈ W) :
    reduce A r (A.map (IsScalarTower.toAlgHom L E (Ω E)) (Additive.ofMul (η₀ ≫ a))) = 0 ↔
      LiesOver L E W P := by
  let b := IsScalarTower.toAlgHom L E (Ω E)
  let V := W.comap b.toRingHom
  have hconst (x : L) : algebraMap L E x ∈ V := by
    change b (algebraMap L E x) ∈ W
    rw [b.commutes, IsScalarTower.algebraMap_apply L W (Ω E)]
    exact (algebraMap L W x).property
  let : Algebra L V := ((algebraMap L E).codRestrict V.toSubring hconst).toAlgebra
  have : IsScalarTower L V E := .of_algebraMap_eq fun _ ↦ rfl
  let inclV := IsScalarTower.toAlgHom L V E
  let inclW := IsScalarTower.toAlgHom L W (Ω E)
  let d : V →ₐ[L] W :=
    ⟨(b.toRingHom.comp V.subtype).codRestrict W.toSubring (fun z ↦ z.2),
      fun x ↦ Subtype.ext ((b.commutes x).trans
        (IsScalarTower.algebraMap_apply L W (Ω E) x))⟩
  let s := r.comp d
  have : IsLocalHom s.toRingHom := local_of_inverse s.toRingHom fun z hz ↦ by
    change b ((z : E)⁻¹) ∈ W
    rw [map_inv₀]
    exact hmax (d z) hz
  obtain ⟨l, hl⟩ := SectionConjecture.exists_valuativeLift V η₀
  let y := specMap s ≫ l
  let q := centre η₀ hP
  let z : A.Point W := Additive.ofMul (specMap d ≫ l ≫ a)
  have hcomp : inclW.comp d = b.comp inclV := AlgHom.ext fun _ ↦ rfl
  have hz : A.map inclW z = A.map b (Additive.ofMul (η₀ ≫ a)) := by
    apply congrArg Additive.ofMul
    change specMap inclW ≫ specMap d ≫ l ≫ a = specMap b ≫ η₀ ≫ a
    rw [← Category.assoc, ← SAV.specMap_comp, hcomp, SAV.specMap_comp, Category.assoc,
      ← Category.assoc (specMap inclV), hl]
  have hred : reduce A r (A.map b (Additive.ofMul (η₀ ≫ a))) =
      (Additive.ofMul (y ≫ a) : A.Point C) := by
    rw [← hz, reduce_map_of_lift]
    apply congrArg Additive.ofMul
    change specMap r ≫ specMap d ≫ l ≫ a = (specMap s ≫ l) ≫ a
    rw [← Category.assoc, ← SAV.specMap_comp, Category.assoc]
  refine (iff_of_eq (congrArg (fun z : A.Point C ↦ z = 0) hred)).trans ((ha y).trans ?_)
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap L E).injective
  let : WeilCurves.FunctionField.IsFunctionField L E := hE.isFunctionField
  have : IsIntegral X.toOver.left :=
    GeometricallyIntegral.isIntegral_of_subsingleton X.toOver.hom
  have : IsLocallyNoetherian X.toOver.left :=
    LocallyOfFiniteType.isLocallyNoetherian X.toOver.hom
  obtain ⟨e, _, _, _, hcmp⟩ := X.exists_model_places η₀ hflat hmono
  have hy : y.left (closedPoint C) = l.left (closedPoint V) := by
    change l.left (Spec.map (CommRingCat.ofHom s.toRingHom) (closedPoint C)) = _
    rw [Spec_closedPoint]
  have hp : (e P).val = q.left (closedPoint L) := by
    obtain ⟨rP, lP, hlP, hq⟩ := exists_centre_lift η₀ hP
    have hrP : IsLocalHom rP.toRingHom :=
      IsLocalHom.of_surjective _ (fun x ↦ ⟨algebraMap L P.valuationSubring x, rP.commutes x⟩)
    have hmem (x : E) : x ∈ P.valuationSubring ↔ 0 ≤ P.ord x :=
      ⟨fun hx ↦ hx.elim (fun h0 ↦ by rw [h0, P.ord_zero]) id, Or.inr⟩
    refine (hcmp P P.valuationSubring hmem lP.left (congrArg Over.Hom.left hlP)).trans ?_
    change lP.left (closedPoint P.valuationSubring) = (centre η₀ hP).left (closedPoint L)
    rw [hq]
    change lP.left (closedPoint P.valuationSubring) =
      lP.left (Spec.map (CommRingCat.ofHom rP.toRingHom) (closedPoint L))
    rw [Spec_closedPoint]
  constructor
  · intro h
    have hyq : y.left (closedPoint C) = q.left (closedPoint L) := by
      rw [h]
      change q.left (Spec.map (CommRingCat.ofHom (algebraMap L C)) (closedPoint C)) = _
      rw [Spec_closedPoint]
    have hV : V ≠ ⊤ := by
      intro htop
      have htop_le : (⊤ : ValuationSubring E) ≤ V := htop.ge
      have : IsLocalHom inclV.toRingHom :=
        local_of_inverse _ (fun z _ ↦ htop_le (show (z : E)⁻¹ ∈ (⊤ : ValuationSubring E) from trivial))
      have hg : η₀.left (closedPoint E) = l.left (closedPoint V) := by
        rw [← hl]
        change l.left (Spec.map (CommRingCat.ofHom inclV.toRingHom) (closedPoint E)) = _
        rw [Spec_closedPoint]
      have hbad : (e P).val = genericPoint X.toOver.left :=
        hp.trans (hyq.symm.trans (hy.trans (hg.symm.trans (eq_generic_of_flat η₀ hflat))))
      have hco : Order.coheight (genericPoint X.toOver.left) = 0 :=
        Order.coheight_eq_zero.mpr (fun x _ ↦ genericPoint_specializes x)
      have hne : Order.coheight (e P).val = 1 := (e P).property
      rw [hbad, hco] at hne
      exact zero_ne_one hne
    let Q₀ : WeilCurves.FunctionField.Place L E := ⟨V, hV, hconst⟩
    let Q := Place.ofWC Q₀
    have hQR : LiesOver L E W Q := fun _ ↦ Q₀.mem_iff_ord_nonneg
    have hQ (x : E) : x ∈ V ↔ 0 ≤ Q.ord x :=
      (hQR x).trans ⟨fun h ↦ h.elim (fun h0 ↦ by rw [h0, Q.ord_zero]) id, Or.inr⟩
    have he := hcmp Q V hQ l.left (congrArg Over.Hom.left hl)
    have heq : e Q = e P := Subtype.ext (he.trans (hy.symm.trans (hyq.trans hp.symm)))
    exact e.injective heq ▸ hQR
  · intro hW
    have hVP (x : E) : x ∈ V ↔ 0 ≤ P.ord x :=
      (hW x).trans ⟨fun h ↦ h.elim (fun h0 ↦ by rw [h0, P.ord_zero]) id, Or.inr⟩
    have he := hcmp P V hVP l.left (congrArg Over.Hom.left hl)
    exact eq_baseChange_of_same_centre q y (hy.trans (he.symm.trans hp))

end
end SectionConjecture.PointKummer

namespace SectionConjecture.PartI

/-- **The zero fiber of a based Abel map** (draft §8, proof of
`lem:graph`). For a generic point, the reduction along a maximal
residue map is evaluation at its center by properness. The fiber of
zero under the Abel map based at `P` is the single point `P` over
every algebraically closed extension. -/
theorem exists_abel_detecting_place {L E : Type} [Field L] [NumberField L] [Field E]
    [Algebra L E] (hE : IsCurveFunctionField L E) (hg : 2 ≤ genus L E)
    {P : Place L E} (hP : P.IsRational) :
    ∃ (A : SAV.AbVar L) (a : A.Point E),
      ∀ (C : Type) [Field C] [Algebra L C] [IsAlgClosed C] (V : ValuationSubring (Ω E))
        [Algebra L V] [IsScalarTower L V (Ω E)] (r : V →ₐ[L] C),
        (∀ z : V, r z ≠ 0 → (z : Ω E)⁻¹ ∈ V) →
          (PointKummer.reduce A r (A.map (IsScalarTower.toAlgHom L E (Ω E)) a) = 0 ↔
            LiesOver L E V P) := by
  obtain ⟨X, η₀, hflat, hmono⟩ := hE.exists_smoothProjCurve
  obtain ⟨A, a, hq, ha⟩ := X.exists_pointed_abel_injective hE hg η₀ hflat hmono hP
  refine ⟨A, Additive.ofMul (η₀ ≫ a), fun C _ _ _ V _ _ r hmax ↦ ?_⟩
  refine PointKummer.reduce_eq_zero_iff_liesOver hE hP X η₀ hflat hmono A a ?_ V r hmax
  let qC := SAV.specMap (Algebra.ofId L C) ≫ PointKummer.centre η₀ hP
  have hqC : (Additive.ofMul (qC ≫ a) : A.Point C) = 0 := by
    change (Additive.ofMul ((SAV.specMap (Algebra.ofId L C) ≫ PointKummer.centre η₀ hP) ≫ a) :
      A.Point C) = 0
    rw [Category.assoc]
    change A.map (Algebra.ofId L C) (Additive.ofMul (PointKummer.centre η₀ hP ≫ a)) = 0
    rw [hq, map_zero]
  intro y
  exact ⟨fun hy ↦ ha C (hy.trans hqC.symm), fun hy ↦ hy ▸ hqC⟩

end SectionConjecture.PartI
