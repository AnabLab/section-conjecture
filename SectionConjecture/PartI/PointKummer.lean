import SectionConjecture.Foundations.ValuativeLift
import OAI.NumberTheory.ShaAV.Pow.Points
import OAI.NumberTheory.ShaAV.Selmer.Finite
import OAI.NumberTheory.ShaAV.Statement.Points
import SectionConjecture.AbelianVarieties.Points
import SectionConjecture.Curves.DivisorClasses
import SectionConjecture.Curves.ModelPlaces
import SectionConjecture.PartI.PointSection
import SectionConjecture.Standard.CurveModel
import SectionConjecture.Standard.Jacobian

/-!
# Kummer theory for point sections modulo closed geometric commutators

For the Abel tests of draft Lemma 9.3 (`lem:fibre`) and Cor 9.4 (`cor:full`), we reduce
a single division point of the generic Abel image at the two places. Geometric lifts act
by constant translations on the division fibre, so their closed commutator subgroup acts
trivially. Agreement modulo this subgroup gives divisibility of the Abel difference at
every positive level. The local divisibility criterion of Lemma 8.1 (`lem:avoid`) then
gives principality. For equal sections over number fields, finite generation of `Pic⁰(F/K)`
(`Divisor.fg_pic0_of_isRational`) gives the same conclusion in `pointSection_injective`.
-/

namespace SectionConjecture

variable {K F : Type} [Field K] [Field F] [Algebra K F]

namespace PointKummer

noncomputable section

open ValuationSubring IsLocalRing

/-- The degree-zero divisor of a pair of rational places. -/
def difference {P Q : Place K F} (hP : P.IsRational) (hQ : Q.IsRational) :
    Divisor.degZero K F :=
  ⟨Finsupp.single P 1 - Finsupp.single Q 1, by
    rw [Divisor.mem_degZero_iff, ← Divisor.degHom_apply, map_sub, Divisor.degHom_apply,
      Divisor.degHom_apply, Divisor.deg_single, Divisor.deg_single,
      show P.degree = 1 from hP, show Q.degree = 1 from hQ, sub_self]⟩

/-- In an affine chart around the special value, the generic coordinates are regular
at the place and reduce to the specified constants. -/
def Specializes {J : SAV.AbVar K} (a : J.Point F) (P : Place K F) (y : J.Point K) : Prop :=
  ∃ (C : AV.Chart J) (f : C.R →ₐ[K] F) (g : C.R →ₐ[K] K),
    C.point f = a ∧ C.point g = y ∧ ∀ u, f u - algebraMap K F (g u) ∈ P.maxSubmodule

section AbelMap

open AlgebraicGeometry CategoryTheory

-- The same valuative lift also gives surjectivity in `generic_bijective` below.
private theorem exists_valuativeLift {X : Over (Spec (.of K))} [IsProper X.hom]
    (W : ValuationSubring F) [Algebra K W] [IsScalarTower K W F] (x : SAV.spec K F ⟶ X) :
    ∃ l : SAV.spec K W ⟶ X, SAV.specMap (IsScalarTower.toAlgHom K W F) ≫ l = x :=
  SectionConjecture.exists_valuativeLift W x

local instance (P : Place K F) : Algebra K P.valuationSubring :=
  ((algebraMap K F).codRestrict P.valuationSubring.toSubring
    fun k => P.mem_valuationSubring_iff.mpr (.inr (P.ord_algebraMap k).ge)).toAlgebra

local instance (P : Place K F) : IsScalarTower K P.valuationSubring F :=
  .of_algebraMap_eq fun _ => rfl

private theorem residue_eq_zero_iff_mem {P : Place K F} (u : P.valuationSubring) :
    residue P.valuationSubring u = 0 ↔ (u : F) ∈ P.maxSubmodule := by
  rw [residue_eq_zero_iff, ← coe_mem_nonunits_iff, mem_nonunits_iff_or]
  change _ ↔ (u : F) = 0 ∨ 0 < P.ord u
  by_cases hu : (u : F) = 0
  · simp [hu]
  · simp [hu, P.mem_valuationSubring_iff, P.ord_inv hu]

-- At a rational place the constants give the entire residue field.
private theorem exists_residueMap {P : Place K F} (hP : P.IsRational) :
    ∃ r : P.valuationSubring →ₐ[K] K, ∀ u : P.valuationSubring,
      (u : F) - algebraMap K F (r u) ∈ P.maxSubmodule := by
  let q := IsScalarTower.toAlgHom K P.valuationSubring (ResidueField P.valuationSubring)
  let i := Algebra.ofId K (ResidueField P.valuationSubring)
  have hq (u : P.valuationSubring) (k : K) :
      q u = i k ↔ (u : F) - algebraMap K F k ∈ P.maxSubmodule := by
    change q u = algebraMap K _ k ↔ _
    rw [← q.commutes, ← sub_eq_zero, ← map_sub]
    exact residue_eq_zero_iff_mem (u - algebraMap K P.valuationSubring k)
  have hi : Function.Surjective i := by
    intro z
    obtain ⟨u, rfl⟩ := residue_surjective z
    obtain ⟨k, hk⟩ := exists_sub_mem_maxSubmodule hP u.2
    exact ⟨k, ((hq u k).mpr hk).symm⟩
  let e := AlgEquiv.ofBijective i ⟨i.injective, hi⟩
  exact ⟨e.symm.toAlgHom.comp q, fun u => (hq u _).mp (e.apply_symm_apply (q u)).symm⟩

/-- The `K`-valued centre of a rational place on the proper model, obtained by
evaluating the valuative lift of `η` at the closed point of its valuation ring. -/
def centre {X : SmoothProjCurve K} (η : SAV.spec K F ⟶ X.toOver)
    {P : Place K F} (hP : P.IsRational) : SAV.spec K K ⟶ X.toOver :=
  SAV.specMap (exists_residueMap hP).choose ≫ (exists_valuativeLift P.valuationSubring η).choose

private theorem specializes_centre {X : SmoothProjCurve K} (η : SAV.spec K F ⟶ X.toOver)
    {J : SAV.AbVar K} (φ : X.toOver ⟶ J.sch) {P : Place K F} (hP : P.IsRational) :
    Specializes (J := J) (Additive.ofMul (η ≫ φ)) P (Additive.ofMul (centre η hP ≫ φ)) := by
  let l := (exists_valuativeLift P.valuationSubring η).choose
  let i := IsScalarTower.toAlgHom K P.valuationSubring F
  let r := (exists_residueMap hP).choose
  have hl : SAV.specMap i ≫ l = η := (exists_valuativeLift P.valuationSubring η).choose_spec
  -- An open containing the closed image contains the image of the whole local spectrum.
  obtain ⟨R, ring, alg, j, hj, hx⟩ := SAV.exists_spec_patch (X := J.sch)
    ((l ≫ φ).left (closedPoint P.valuationSubring))
  let C : AV.Chart J := { R := R, inclusion := j }
  obtain ⟨d, hd⟩ := SAV.lift_spec_patch j (l ≫ φ) (by
    rintro _ ⟨x, rfl⟩
    exact ((specializes_closedPoint x).map (l ≫ φ).left.continuous).mem_open
      j.left.opensRange.isOpen hx)
  have eval {L : Type} [Field L] [Algebra K L] (f : P.valuationSubring →ₐ[K] L) :
      C.point (f.comp d) = Additive.ofMul (SAV.specMap f ≫ l ≫ φ) := by
    change Additive.ofMul (SAV.specMap (f.comp d) ≫ j) = _
    rw [SAV.specMap_comp, Category.assoc, hd]
  refine ⟨C, i.comp d, r.comp d, ?_, ?_, fun u => (exists_residueMap hP).choose_spec (d u)⟩
  · rw [eval, ← Category.assoc, hl]
  · rw [eval, ← Category.assoc]
    rfl

/-- **Places on the given smooth proper model.** Draft Cor 9.4 (`cor:full`), last sentence.
Apply the model comparison to the valuative lift. The residue map of a rational place
is surjective, so the induced map on spectra takes the unique point of `Spec K` to
the closed point of the valuation ring. -/
theorem exists_place_comparison_of_charZero [CharZero K] (_hF : IsCurveFunctionField K F)
    (X : SmoothProjCurve K) [AlgebraicGeometry.IsIntegral X.toOver.left]
    [IsLocallyNoetherian X.toOver.left] (η : SAV.spec K F ⟶ X.toOver)
    (hflat : Flat η.left) (hmono : Mono η.left) :
    ∃ (e : Place K F ≃ X.PrimeDivisor) (t : F ≃+* X.toOver.left.functionField),
      (∀ P : Place K F, P.degree = X.toOver.hom.residueDegree (e P).val) ∧
      (∀ (P : Place K F) (f : F), f ≠ 0 → P.ord f = X.toOver.left.ord (t f) (e P).val) ∧
      ∀ (P : Place K F) (hP : P.IsRational),
        (e P).val = (centre η hP).left (⊥ : PrimeSpectrum K) := by
  obtain ⟨e, t, hdeg, hord, hcentre⟩ := X.exists_model_places η hflat hmono
  refine ⟨e, t, hdeg, hord, fun P hP => ?_⟩
  let l := (exists_valuativeLift P.valuationSubring η).choose
  let r := (exists_residueMap hP).choose
  have hmem (f : F) : f ∈ P.valuationSubring ↔ 0 ≤ P.ord f := by
    rw [P.mem_valuationSubring_iff]
    exact ⟨fun h => h.elim (fun hf => by rw [hf, P.ord_zero]) id, Or.inr⟩
  have hl : SAV.specMap (IsScalarTower.toAlgHom K P.valuationSubring F) ≫ l = η :=
    (exists_valuativeLift P.valuationSubring η).choose_spec
  have hlocal : IsLocalHom r.toRingHom :=
    IsLocalHom.of_surjective _ fun a => ⟨algebraMap K P.valuationSubring a, r.commutes a⟩
  have hleft := congrArg (fun f : SAV.spec K F ⟶ X.toOver => f.left) hl
  apply (hcentre P P.valuationSubring hmem l.left hleft).trans
  change l.left (closedPoint P.valuationSubring) =
    l.left (Spec.map (CommRingCat.ofHom r.toRingHom) (⊥ : PrimeSpectrum K))
  rw [Subsingleton.elim (⊥ : PrimeSpectrum K) (closedPoint K)]
  exact congrArg l.left (Spec_closedPoint (f := CommRingCat.ofHom r.toRingHom)).symm

/-- Place comparison for the Abel map over a number field, draft Cor 9.4 (`cor:full`). -/
theorem exists_place_comparison [NumberField K] (hF : IsCurveFunctionField K F)
    (X : SmoothProjCurve K) [AlgebraicGeometry.IsIntegral X.toOver.left]
    [IsLocallyNoetherian X.toOver.left] (η : SAV.spec K F ⟶ X.toOver)
    (hflat : Flat η.left) (hmono : Mono η.left) :
    ∃ (e : Place K F ≃ X.PrimeDivisor) (t : F ≃+* X.toOver.left.functionField),
      (∀ P : Place K F, P.degree = X.toOver.hom.residueDegree (e P).val) ∧
      (∀ (P : Place K F) (f : F), f ≠ 0 → P.ord f = X.toOver.left.ord (t f) (e P).val) ∧
      ∀ (P : Place K F) (hP : P.IsRational),
        (e P).val = (centre η hP).left (⊥ : PrimeSpectrum K) :=
  exists_place_comparison_of_charZero hF X η hflat hmono

open TauCeti.AlgebraicGeometry.WeilDivisor in
/-- **Jacobian comparison on a given model.** Draft Cor 9.4 (`cor:full`), last sentence.
Push divisors forward along the place correspondence. Degrees and principal divisors
are preserved in both directions, so the class map of the Jacobian based at the centre
of `Q` induces the desired isomorphism and sends rational differences to Abel images. -/
theorem exists_jacobian_comparison_of_charZero [CharZero K] (hF : IsCurveFunctionField K F)
    {Q : Place K F} (hQ : Q.IsRational) (X : SmoothProjCurve K) (η : SAV.spec K F ⟶ X.toOver)
    (hflat : Flat η.left) (hmono : Mono η.left) :
    ∃ (J : SAV.AbVar K) (φ : X.toOver ⟶ J.sch) (e : Divisor.Pic0 K F ≃+ J.Point K),
      ∀ (P : Place K F) (hP : P.IsRational),
        Additive.ofMul (centre η hP ≫ φ) = e (QuotientAddGroup.mk (difference hP hQ)) := by
  have : AlgebraicGeometry.IsIntegral X.toOver.left :=
    GeometricallyIntegral.isIntegral_of_subsingleton X.toOver.hom
  have : IsLocallyNoetherian X.toOver.left :=
    LocallyOfFiniteType.isLocallyNoetherian X.toOver.hom
  obtain ⟨e, t, hdeg, hord, hcentre⟩ :=
    exists_place_comparison_of_charZero hF X η hflat hmono
  obtain ⟨J, φ, cl, hsurj, hker, habel⟩ := X.exists_jacobian (centre η hQ)
  -- The preimage of the weighted degree-zero subgroup is exactly our degree-zero subgroup.
  have hzero : Divisor.degZero K F = X.DivisorsZero.comap (pushforward e) := by
    ext D
    rw [Divisor.mem_degZero_iff, AddSubgroup.mem_comap, mem_weightedDegreeZeroSubgroup,
      weightedDegree_pushforward, weightedDegree_apply]
    simp only [Function.comp_apply, Divisor.deg, hdeg]
  let reindex : Divisor.degZero K F →+ X.DivisorsZero :=
    ((pushforward e).addSubgroupComap X.DivisorsZero).comp
      (AddEquiv.addSubgroupCongr hzero).toAddMonoidHom
  have hcoeff (D : Divisor.degZero K F) (P : Place K F) : (reindex D).val (e P) = D.val P :=
    Finsupp.mapDomain_apply_of_injective e.injective D.val P
  have hpush : Function.Surjective (pushforward e) :=
    Finsupp.mapDomain_surjective e.surjective
  have hreindex : Function.Surjective reindex :=
    ((pushforward e).addSubgroupComap_surjective X.DivisorsZero hpush).comp
      (AddEquiv.addSubgroupCongr hzero).surjective
  let c := cl.comp reindex
  have hc : Function.Surjective c := hsurj.comp hreindex
  have hk : c.ker = (Divisor.principals K F).addSubgroupOf (Divisor.degZero K F) := by
    ext D
    rw [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf, Divisor.mem_principals_iff,
      show c D = cl (reindex D) from rfl, hker]
    constructor
    · rintro ⟨g, hg⟩
      have hf : t.symm g.val ≠ 0 := (map_ne_zero_iff t.symm t.symm.injective).mpr g.ne_zero
      refine ⟨t.symm g.val, hf, fun P => ?_⟩
      rw [← hcoeff D P, hg, hord P _ hf, t.apply_symm_apply]
    · rintro ⟨f, hf, hD⟩
      refine ⟨Units.mk0 (t f) ((map_ne_zero_iff t t.injective).mpr hf), fun x => ?_⟩
      obtain ⟨P, rfl⟩ := e.surjective x
      exact (hcoeff D P).trans ((hD P).trans (hord P f hf))
  refine ⟨J, φ, (QuotientAddGroup.quotientAddEquivOfEq hk.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective c hc), fun P hP => ?_⟩
  change Additive.ofMul (centre η hP ≫ φ) = cl (reindex (difference hP hQ))
  apply habel _ (e P) (e Q) (hcentre P hP) (hcentre Q hQ)
  exact pushforward_pointDifference e P Q

/-- Jacobian comparison over a number field for draft Cor 9.4 (`cor:full`). -/
theorem exists_jacobian_comparison [NumberField K] (hF : IsCurveFunctionField K F)
    {Q : Place K F} (hQ : Q.IsRational) (X : SmoothProjCurve K) (η : SAV.spec K F ⟶ X.toOver)
    (hflat : Flat η.left) (hmono : Mono η.left) :
    ∃ (J : SAV.AbVar K) (φ : X.toOver ⟶ J.sch) (e : Divisor.Pic0 K F ≃+ J.Point K),
      ∀ (P : Place K F) (hP : P.IsRational),
        Additive.ofMul (centre η hP ≫ φ) = e (QuotientAddGroup.mk (difference hP hQ)) :=
  exists_jacobian_comparison_of_charZero hF hQ X η hflat hmono

/-- **The Abel map on the function field.** Draft Cor 9.4 (`cor:full`), last sentence.
Apply the Jacobian comparison on a smooth proper model. The quotient by principal
divisors gives the class map and its kernel. The generic value of the Abel morphism
specializes at each rational place by evaluating its valuative lift in an affine chart. -/
theorem exists_abel_map_of_charZero [CharZero K] (hF : IsCurveFunctionField K F)
    {Q : Place K F} (hQ : Q.IsRational) :
    ∃ (J : SAV.AbVar K) (cl : Divisor.degZero K F →+ J.Point K) (a : J.Point F),
      Function.Surjective cl ∧
      (∀ D, cl D = 0 ↔ D.val ∈ Divisor.principals K F) ∧
      ∀ (P : Place K F) (hP : P.IsRational), Specializes a P (cl (difference hP hQ)) := by
  obtain ⟨X, η, hflat, hmono⟩ := hF.exists_smoothProjCurve
  obtain ⟨J, φ, e, he⟩ := exists_jacobian_comparison_of_charZero hF hQ X η hflat hmono
  let H := (Divisor.principals K F).addSubgroupOf (Divisor.degZero K F)
  refine ⟨J, e.toAddMonoidHom.comp (QuotientAddGroup.mk' H), Additive.ofMul (η ≫ φ),
    e.surjective.comp (QuotientAddGroup.mk'_surjective H), ?_, ?_⟩
  · intro D
    change e (QuotientAddGroup.mk D) = 0 ↔ _
    rw [e.map_eq_zero_iff, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
  · intro P hP
    have hs := specializes_centre η φ hP
    rw [he P hP] at hs
    exact hs

/-- The Abel map over a number field for draft Cor 9.4 (`cor:full`). -/
theorem exists_abel_map [NumberField K] (hF : IsCurveFunctionField K F)
    {Q : Place K F} (hQ : Q.IsRational) :
    ∃ (J : SAV.AbVar K) (cl : Divisor.degZero K F →+ J.Point K) (a : J.Point F),
      Function.Surjective cl ∧
      (∀ D, cl D = 0 ↔ D.val ∈ Divisor.principals K F) ∧
      ∀ (P : Place K F) (hP : P.IsRational), Specializes a P (cl (difference hP hQ)) :=
  exists_abel_map_of_charZero hF hQ

end AbelMap

section Valuation

open AlgebraicGeometry CategoryTheory

variable (J : SAV.AbVar K)

/-- **Points over a domain inject into points over a field containing it.** For an injective
`i : L → M` from a domain into a field, `Spec M → Spec L` is dominant and `Spec L` is reduced, so
a morphism from `Spec L` to the separated `J` is determined by its composite with it. This gives
uniqueness over a valuation ring and injectivity on constants. -/
theorem map_injective {L M : Type} [CommRing L] [IsDomain L] [Field M]
    [Algebra K L] [Algebra K M] (i : L →ₐ[K] M) (hi : Function.Injective i) :
    Function.Injective (J.map i) := by
  intro x y h
  have : AlgebraicGeometry.IsReduced (SAV.spec K L).left :=
    inferInstanceAs (AlgebraicGeometry.IsReduced (Spec (.of L)))
  have : IsDominant (SAV.specMap i).left := by
    constructor
    change DenseRange (PrimeSpectrum.comap i.toRingHom)
    rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical,
      (RingHom.injective_iff_ker_eq_bot i.toRingHom).mp hi]
    exact bot_le
  apply congrArg Additive.ofMul (a₁ := Additive.toMul x) (a₂ := Additive.toMul y)
  ext1
  exact ext_of_isDominant_of_isSeparated J.sch.hom
    ((Additive.toMul x).w.trans (Additive.toMul y).w.symm) (SAV.specMap i).left
    (congrArg (fun z => (Additive.toMul z).left) h)

variable {W : ValuationSubring (Ω F)} [Algebra K W] [IsScalarTower K W (Ω F)]

private abbrev incl (K : Type) [Field K] [Algebra K F] (W : ValuationSubring (Ω F))
    [Algebra K W] [IsScalarTower K W (Ω F)] : W →ₐ[K] Ω F :=
  IsScalarTower.toAlgHom K W (Ω F)

-- The restriction to the generic point is bijective by the valuative criterion.
private theorem generic_bijective : Function.Bijective (J.map (incl K W)) := by
  refine ⟨map_injective J (incl K W) Subtype.val_injective, fun x => ?_⟩
  obtain ⟨l, hl⟩ := exists_valuativeLift W (Additive.toMul x)
  exact ⟨Additive.ofMul l, congrArg Additive.ofMul hl⟩

private abbrev gal (K : Type) [Field K] [Algebra K F] (σ : Gal(Ω F / F)) :
    Ω F →ₐ[K] Ω F := σ.toAlgHom.restrictScalars K

private abbrev base (K F : Type) [Field K] [Field F] [Algebra K F] : F →ₐ[K] Ω F :=
  IsScalarTower.toAlgHom K F (Ω F)

variable {L : Type} [Field L] [Algebra K L]

/-- Specialize an abelian-variety point along a place by the valuative criterion of
properness. This is the reduction of division points in Proposition 9.1 (`prop:pairtest`). -/
def reduce (r : W →ₐ[K] L) : J.Point (Ω F) →+ J.Point L :=
  (J.map r).comp (AddEquiv.ofBijective (J.map (incl K W))
    (generic_bijective J)).symm.toAddMonoidHom

private theorem reduce_map (r : W →ₐ[K] L) (z : J.Point W) :
    reduce J r (J.map (incl K W) z) = J.map r z := by
  let e := AddEquiv.ofBijective (J.map (incl K W)) (generic_bijective J)
  change J.map r (e.symm (e z)) = _
  rw [e.symm_apply_apply]

private theorem reduce_act (r : W →ₐ[K] L) (τ : decompositionSubgroup F W)
    (g : L →ₐ[K] L) (hg : ∀ z : W, r (τ • z) = g (r z)) (x : J.Point (Ω F)) :
    reduce J r (J.map (gal K τ.val) x) = J.map g (reduce J r x) := by
  let t : W →ₐ[K] W :=
    { MulSemiringAction.toRingHom (decompositionSubgroup F W) W τ with
      commutes' := fun k => by
        apply Subtype.ext
        change gal K τ.val (incl K W (algebraMap K W k)) = incl K W (algebraMap K W k)
        rw [AlgHom.commutes, AlgHom.commutes] }
  have ht : (gal K τ.val).comp (incl K W) = (incl K W).comp t := AlgHom.ext fun _ => rfl
  have he : r.comp t = g.comp r := AlgHom.ext hg
  obtain ⟨z, rfl⟩ := (generic_bijective J (W := W)).2 x
  rw [← J.map_comp, ht, J.map_comp, reduce_map, reduce_map, ← J.map_comp, he, J.map_comp]

private def constants {P : Place K F} (hW : LiesOver K F W P) : Kbar K F →ₐ[K] W :=
  { (Kbar K F).val.toRingHom.codRestrict W.toSubring (coe_mem_of_liesOver hW) with
    commutes' := fun k => Subtype.ext ((incl K W).commutes k).symm }

private theorem reduce_const {P : Place K F} (hW : LiesOver K F W P) (r : W →ₐ[K] L)
    (t : J.Point (Kbar K F)) :
    reduce J r (J.map (Kbar K F).val t) = J.map (r.comp (constants hW)) t := by
  have h : (Kbar K F).val = (incl K W).comp (constants hW) := AlgHom.ext fun _ => rfl
  rw [h, J.map_comp, reduce_map, J.map_comp]

private theorem reduce_chart {P : Place K F} (hW : LiesOver K F W P) (r : W →ₐ[K] L)
    (hr : ∀ z : W, residue W z = 0 → r z = 0) {a : J.Point F} {y : J.Point K}
    (h : Specializes a P y) :
    reduce J r (J.map (base K F) a) = J.map (Algebra.ofId K L) y := by
  obtain ⟨C, f, g, rfl, rfl, hfg⟩ := h
  have hm (u : C.R) : base K F (f u) ∈ W := by
    have hd := (W.valuation_le_one_iff _).mp
      (valuation_lt_one_of_mem_maxSubmodule hW (hfg u)).le
    rw [map_sub, ← IsScalarTower.algebraMap_apply] at hd
    change algebraMap F (Ω F) (f u) ∈ W
    simpa only [sub_add_cancel] using add_mem hd (algebraMap_mem_of_liesOver hW (g u))
  let d : C.R →ₐ[K] W :=
    { ((base K F).comp f).toRingHom.codRestrict W.toSubring hm with
      commutes' := fun k => Subtype.ext
        ((((base K F).comp f).commutes k).trans ((incl K W).commutes k).symm) }
  have he : r.comp d = (Algebra.ofId K L).comp g := by
    refine AlgHom.ext fun u => ?_
    change r (d u) = algebraMap K L (g u)
    rw [← r.commutes, ← sub_eq_zero, ← map_sub]
    apply hr
    rw [residue_eq_zero_iff, W.valuation_lt_one_iff]
    change W.valuation (base K F (f u) - incl K W (algebraMap K W (g u))) < 1
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply K F (Ω F)]
    have hv := valuation_lt_one_of_mem_maxSubmodule hW (hfg u)
    rw [map_sub] at hv
    exact hv
  let z : J.Point W := Additive.ofMul (SAV.specMap d ≫ C.inclusion)
  have hz : J.map (incl K W) z = J.map (base K F) (C.point f) := by
    rw [AV.Chart.map_point]
    change Additive.ofMul (SAV.specMap (incl K W) ≫ SAV.specMap d ≫ C.inclusion) = _
    rw [← Category.assoc, ← SAV.specMap_comp]
    rfl
  rw [← hz, reduce_map, AV.Chart.map_point, ← he]
  change Additive.ofMul (SAV.specMap r ≫ SAV.specMap d ≫ C.inclusion) = _
  rw [← Category.assoc, ← SAV.specMap_comp]
  rfl

end Valuation

/-- Specializing a division point gives a local Kummer representative for the
specialized generic point. Draft Proposition 9.1 (`prop:pairtest`) and Criterion 6.1
(`crit:sc`). -/
theorem exists_local_division_specialization [NumberField K]
    (J : SAV.AbVar K) (v : SAV.Place K) (φ : AlgebraicClosure K ≃ₐ[K] Kbar K F)
    (f : GK K F → Pi1 K F) (W : ValuationSubring (Ω F))
    [Algebra K W] [IsScalarTower K W (Ω F)]
    (r : W →ₐ[K] AlgebraicClosure v.Completion) (c : Kbar K F →ₐ[K] W)
    (hc : ∀ x, (c x : Ω F) = x)
    (hr : ∀ x, r (c (φ x)) = (v.lift K).top x)
    (hequiv : ∀ g : SAV.GK v.Completion, ∃ τ : decompositionSubgroup F W,
      (τ.val : Pi1 K F) = f (φ.autCongr ((v.lift K).res g)) ∧
        ∀ z : W, r (τ • z) = g (r z))
    (a b : J.Point (Ω F)) (N : ℕ) (hb : N • b = a)
    (y : J.Point v.Completion) (hy : reduce J r a = J.toGeom v.Completion y)
    (d : SAV.GK v.Completion → J.Point (AlgebraicClosure K))
    (hd : ∀ (g : SAV.GK v.Completion) (σ : Gal(Ω F / F)),
      (σ : Pi1 K F) = f (φ.autCongr ((v.lift K).res g)) →
      J.map (Kbar K F).val (J.map φ.toAlgHom (d g)) =
        J.map (σ.toAlgHom.restrictScalars K) b - b) :
    ∃ Q : J.Point (AlgebraicClosure v.Completion), N • Q = J.toGeom v.Completion y ∧
      ∀ g, (J.d v.Completion Q).val g = J.map (v.lift K).top (d g) := by
  have hinc : (incl K W).comp c = (Kbar K F).val := AlgHom.ext hc
  have htop : (r.comp c).comp φ.toAlgHom = (v.lift K).top := AlgHom.ext hr
  have hconst (x : J.Point (AlgebraicClosure K)) :
      reduce J r (J.map (Kbar K F).val (J.map φ.toAlgHom x)) = J.map (v.lift K).top x := by
    rw [← hinc, J.map_comp, reduce_map, ← J.map_comp, ← J.map_comp, htop]
  refine ⟨reduce J r b, ?_, ?_⟩
  · rw [← map_nsmul, hb, hy]
  · intro g
    obtain ⟨τ, hτ, hτr⟩ := hequiv g
    change J.map (g.toAlgHom.restrictScalars K) (reduce J r b) - reduce J r b = _
    rw [← reduce_act J r τ _ hτr, ← map_sub, ← hd g τ.val hτ, hconst]

/-- At a prolongation of a rational place, the residue field is the algebraic closure
of the constants. The identified residue map respects the decomposition action. This
gives the specialization at the local point used in Proposition 9.1 (`prop:pairtest`). -/
theorem exists_equivariant_residue_of_liesOver {k L : Type} [Field k] [Field L] [Algebra k L]
    {P : Place k L} {W : ValuationSubring (Ω L)} (hP : P.IsRational) (hW : LiesOver k L W P) :
    ∃ (_ : Algebra k W) (_ : IsScalarTower k W (Ω L)) (r : W →ₐ[k] Kbar k L)
      (c : Kbar k L →ₐ[k] W), (∀ x, (c x : Ω L) = x) ∧ r.comp c = AlgHom.id k (Kbar k L) ∧
        (∀ z : W, residue W z = 0 → r z = 0) ∧
        ∀ (τ : decompositionSubgroup L W) (z : W), r (τ • z) = res k L τ.val (r z) := by
  let : Algebra k W :=
    ((algebraMap k (Ω L)).codRestrict W.toSubring (algebraMap_mem_of_liesOver hW)).toAlgebra
  let : IsScalarTower k W (Ω L) := .of_algebraMap_eq fun _ ↦ rfl
  let c : Kbar k L →ₐ[k] W :=
    { (Kbar k L).val.toRingHom.codRestrict W.toSubring (coe_mem_of_liesOver hW) with
      commutes' := fun x ↦ Subtype.ext ((IsScalarTower.toAlgHom k W (Ω L)).commutes x).symm }
  let q : W →ₐ[k] ResidueField W := IsScalarTower.toAlgHom k W (ResidueField W)
  let i := q.comp c
  have hi : Function.Surjective i := by
    intro z
    obtain ⟨z, rfl⟩ := residue_surjective z
    obtain ⟨a, _, ha⟩ := exists_residue_eq_of_liesOver hP hW z
    exact ⟨a, ha.symm⟩
  let e := AlgEquiv.ofBijective i ⟨i.injective, hi⟩
  let r := e.symm.toAlgHom.comp q
  have hr (a : Kbar k L) : r (c a) = a := e.symm_apply_apply a
  refine ⟨inferInstance, inferInstance, r, c, fun _ ↦ rfl, AlgHom.ext hr, ?_, ?_⟩
  · exact fun z hz ↦ (congrArg e.symm hz).trans (map_zero _)
  · intro τ z
    obtain ⟨a, _, ha⟩ := exists_residue_eq_of_liesOver hP hW z
    have hq : q z = q (c a) := ha
    have hq' : q (τ • z) = q (τ • c a) := by
      change residue W (τ • z) = residue W (τ • c a)
      rw [ResidueField.residue_smul, ResidueField.residue_smul]
      exact congrArg (τ • ·) hq
    have ht : τ • c a = c (res k L τ.val a) :=
      Subtype.ext (res_apply_coe k L τ.val a).symm
    rw [ht] at hq'
    rw [show r z = a from (congrArg e.symm hq).trans (hr a)]
    exact (congrArg e.symm hq').trans (hr _)

/-- A rational point section supplies a place homomorphism equivariant for its decomposition
lifts, as needed for the local Kummer comparison in Proposition 9.1 (`prop:pairtest`). -/
theorem exists_placeHom_of_isPointSection {k L : Type} [Field k] [Field L] [Algebra k L]
    [CharZero k] (P : Place k L) (hP : P.IsRational) (u : GaloisSection k L)
    (hu : IsPointSection k L P u) :
    ∃ (W : ValuationSubring (Ω L)) (_ : Algebra k W) (_ : IsScalarTower k W (Ω L))
      (r : W →ₐ[k] Kbar k L) (c : Kbar k L →ₐ[k] W),
      (∀ x, (c x : Ω L) = x) ∧ r.comp c = AlgHom.id k (Kbar k L) ∧
        ∀ g : GK k L, ∃ τ : decompositionSubgroup L W,
          (τ.val : Pi1 k L) = u.toHom g ∧ ∀ z : W, r (τ • z) = g (r z) := by
  obtain ⟨W, hW, hdecomp⟩ := hu
  obtain ⟨alg, tower, r, c, hc, hr, _, hres⟩ := exists_equivariant_residue_of_liesOver hP hW
  refine ⟨W, alg, tower, r, c, hc, hr, fun g ↦ ?_⟩
  obtain ⟨σ, hσ, hπ⟩ := hdecomp g
  let τ : decompositionSubgroup L W := ⟨σ, hσ⟩
  refine ⟨τ, hπ, fun z ↦ ?_⟩
  rw [hres, show res k L τ.val = g from u.isSection g σ hπ]

open scoped Pointwise

/-- Pull a local point section's residue map back along the embedding of algebraic closures.
The decomposition lift specializes compatibly with the local Galois action, as needed for
the local Kummer comparison in Proposition 9.1 (`prop:pairtest`). -/
theorem exists_placeHom_pullback_of_isPointSection
    {K F k L A : Type} [Field K] [Field F] [Algebra K F] [Field k] [Field L] [Algebra k L]
    [CharZero k] [Field A] [Algebra K A]
    (P : Place k L) (hP : P.IsRational) (u : GaloisSection k L) (hu : IsPointSection k L P u)
    (e : Ω F →+* Ω L) (j : Gal(Ω L / L) →* Gal(Ω F / F))
    (hj : ∀ σ x, e (j σ x) = σ (e x))
    (ψ : Kbar K F →+* Kbar k L) (hψ : ∀ x : Kbar K F, e x = (ψ x : Ω L))
    (b : Kbar k L →+* A)
    (hb : ∀ x : K, b (ψ (algebraMap K (Kbar K F) x)) = algebraMap K A x) :
    ∃ (W : ValuationSubring (Ω F)) (_ : Algebra K W) (_ : IsScalarTower K W (Ω F))
      (r : W →ₐ[K] A) (c : Kbar K F →ₐ[K] W), (∀ x, (c x : Ω F) = x) ∧
        (∀ x, r (c x) = b (ψ x)) ∧ ∀ g : GK k L,
          ∃ (τ : Gal(Ω L / L)) (ρ : decompositionSubgroup F W),
            (τ : Pi1 k L) = u.toHom g ∧ ρ.val = j τ ∧
              ∀ z : W, ∃ x : Kbar k L, r z = b x ∧ r (ρ • z) = b (g x) := by
  obtain ⟨V, _, _, r₀, c₀, hc₀, hr₀, hact⟩ := exists_placeHom_of_isPointSection P hP u hu
  let W := V.comap e
  have hW (x : Kbar K F) : (x : Ω F) ∈ W := by
    change e x ∈ V
    rw [hψ x, ← hc₀ (ψ x)]
    exact (c₀ (ψ x)).property
  have hbase (x : K) : algebraMap K (Ω F) x ∈ W := hW (algebraMap K (Kbar K F) x)
  let : Algebra K W := ((algebraMap K (Ω F)).codRestrict W.toSubring hbase).toAlgebra
  let : IsScalarTower K W (Ω F) := .of_algebraMap_eq fun _ ↦ rfl
  let c : Kbar K F →ₐ[K] W :=
    ⟨(Kbar K F).val.toRingHom.codRestrict W.toSubring hW, fun _ ↦ Subtype.ext rfl⟩
  let f : W →+* V := (e.comp W.subtype).codRestrict V.toSubring fun z ↦ z.property
  have hfc (x : Kbar K F) : f (c x) = c₀ (ψ x) :=
    Subtype.ext ((hψ x).trans (hc₀ (ψ x)).symm)
  have hrfc (x : Kbar K F) : r₀ (f (c x)) = ψ x := by
    rw [hfc]
    exact DFunLike.congr_fun hr₀ (ψ x)
  let r : W →ₐ[K] A :=
    ⟨b.comp (r₀.toRingHom.comp f), fun x ↦ by
      change b (r₀ (f (algebraMap K W x))) = algebraMap K A x
      rw [← c.commutes x, hrfc, hb]⟩
  have hcomap (σ : Gal(Ω L / L)) : (σ • V).comap e = j σ • W := by
    ext x
    simp only [W, ValuationSubring.mem_comap, mem_pointwise_smul_iff_inv_smul_mem,
      AlgEquiv.smul_def, ← hj, map_inv]
  refine ⟨W, inferInstance, inferInstance, r, c, fun _ ↦ rfl, fun x ↦ congrArg b (hrfc x), ?_⟩
  intro g
  obtain ⟨τ, hτ, heval⟩ := hact g
  have hstab : j τ.val ∈ decompositionSubgroup F W :=
    MulAction.mem_stabilizer_iff.mpr ((hcomap τ.val).symm.trans
      (congrArg (fun U : ValuationSubring (Ω L) ↦ U.comap e)
        (MulAction.mem_stabilizer_iff.mp τ.property)))
  let ρ : decompositionSubgroup F W := ⟨j τ.val, hstab⟩
  refine ⟨τ.val, ρ, hτ, rfl, fun z ↦ ⟨r₀ (f z), rfl, ?_⟩⟩
  have hf : f (ρ • z) = τ • f z := Subtype.ext (hj τ.val (z : Ω F))
  change b (r₀ (f (ρ • z))) = b (g (r₀ (f z)))
  rw [hf, heval]

variable (J : SAV.AbVar K) {P : Place K F} {W : ValuationSubring (Ω F)}

private abbrev valuationAlgebra (hW : LiesOver K F W P) : Algebra K W :=
  ((algebraMap K (Ω F)).codRestrict W.toSubring (algebraMap_mem_of_liesOver hW)).toAlgebra

-- Even over a nonrational place inertia fixes the reduction, and constants inject.
private theorem inertia_difference (hW : LiesOver K F W P) (τ : decompositionSubgroup F W)
    (hτ : τ ∈ inertiaSubgroup F W) (x : J.Point (Ω F)) (t : J.Point (Kbar K F))
    (ht : J.map (Kbar K F).val t = J.map (gal K τ.val) x - x) : t = 0 := by
  let := valuationAlgebra hW
  let : IsScalarTower K W (Ω F) := .of_algebraMap_eq fun _ => rfl
  let r : W →ₐ[K] ResidueField W := IsScalarTower.toAlgHom K W (ResidueField W)
  have hg (z : W) : r (τ • z) = AlgHom.id K _ (r z) := by
    change residue W (τ • z) = residue W z
    rw [ResidueField.residue_smul]
    exact congrArg (fun φ => φ (residue W z)) (MonoidHom.mem_ker.mp hτ)
  apply map_injective J (r.comp (constants hW)) (r.comp (constants hW)).injective
  rw [map_zero, ← reduce_const, ht, map_sub, reduce_act J r τ _ hg, J.map_id, sub_self]

-- Above rational places use the constants to identify the residue field with K̄.
private theorem exists_reduction (hP : P.IsRational) (hW : LiesOver K F W P) :
    ∃ red : J.Point (Ω F) →+ J.Point (Kbar K F),
      (∀ t, red (J.map (Kbar K F).val t) = t) ∧
      (∀ σ ∈ decompositionSubgroup F W, ∀ x,
        red (J.map (gal K σ) x) = J.map (res K F σ).toAlgHom (red x)) ∧
      ∀ a y, Specializes (J := J) a P y →
        red (J.map (base K F) a) = J.map (Algebra.ofId K (Kbar K F)) y := by
  obtain ⟨_, _, r, c, hc, hr, hz, heq⟩ := exists_equivariant_residue_of_liesOver hP hW
  have hcc : constants hW = c := AlgHom.ext fun x ↦ Subtype.ext (hc x).symm
  refine ⟨reduce J r, fun t => ?_, fun σ hσ x => ?_, fun a y h => ?_⟩
  · rw [reduce_const J hW, hcc, hr, J.map_id]
  · exact reduce_act J r ⟨σ, hσ⟩ _ (heq ⟨σ, hσ⟩) x
  · exact reduce_chart J hW r hz h

private theorem descent [CharZero K] (y : J.Point (Kbar K F))
    (hy : ∀ g : GK K F, J.map g.toAlgHom y = y) :
    ∃ z : J.Point K, J.map (Algebra.ofId K (Kbar K F)) z = y := by
  obtain ⟨z, hz⟩ := SAV.spec_descent_of_fixed (X := J.sch) (Algebra.ofId K (Kbar K F))
    (fun g : GK K F => g.toAlgHom)
    (fun x => (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) x).mpr)
    (Additive.toMul y) (fun g => congrArg Additive.toMul (hy g))
  exact ⟨Additive.ofMul z, congrArg Additive.ofMul hz⟩

private theorem act_mul (σ τ : Gal(Ω F / F)) (x : J.Point (Ω F)) :
    J.map (gal K (σ * τ)) x = J.map (gal K σ) (J.map (gal K τ) x) :=
  J.map_comp (gal K σ) (gal K τ) x

private theorem fixed_base (σ : Gal(Ω F / F)) (a : J.Point F) :
    J.map (gal K σ) (J.map (base K F) a) = J.map (base K F) a := by
  rw [← J.map_comp, show (gal K σ).comp (base K F) = base K F from AlgHom.ext σ.commutes]

private theorem closed_stabilizer (x : J.Point (Ω F)) :
    IsClosed {σ : Gal(Ω F / F) | J.map (gal K σ) x = x} := by
  obtain ⟨C, f, rfl⟩ := AV.exists_chart x
  have he : {σ : Gal(Ω F / F) | J.map (gal K σ) (C.point f) = C.point f} =
      ⋂ u : C.R, {σ : Gal(Ω F / F) | σ (f u) = f u} := by
    ext σ
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, AV.Chart.map_point,
      C.point_injective.eq_iff]
    exact ⟨fun h u => DFunLike.congr_fun h u, fun h => AlgHom.ext h⟩
  rw [he]
  exact isClosed_iInter fun u => (isLocallyConstant_apply (f u)).isClosed_fiber _

/-- The subgroup fixing a point over the algebraic closure is closed in the Krull topology. -/
theorem isClosed_pointStabilizer (x : J.Point (Ω F)) :
    IsClosed {σ : Gal(Ω F / F) | J.map (σ.toAlgHom.restrictScalars K) x = x} :=
  closed_stabilizer J x

local instance : MulAction Gal(Ω F / F) (J.Point (Ω F)) where
  smul g x := J.map (gal K g) x
  one_smul x := J.map_id x
  mul_smul g h x := act_mul J g h x

variable {N : ℕ} {a : J.Point F} {b : J.Point (Ω F)}

private theorem act_division (hb : N • b = J.map (base K F) a) (σ : Gal(Ω F / F)) :
    N • J.map (gal K σ) b = J.map (base K F) a := by
  rw [← map_nsmul, hb, fixed_base]

variable [CharZero K]

private theorem constant_difference (hN : 0 < N) (hb : N • b = J.map (base K F) a)
    (σ : Gal(Ω F / F)) :
    ∃ t : J.Point (Kbar K F), J.map (Kbar K F).val t = J.map (gal K σ) b - b := by
  have : IsAlgClosed (Kbar K F) := IsAlgClosure.isAlgClosed K
  have h : N • (J.map (gal K σ) b - b) = 0 := by
    rw [smul_sub, ← map_nsmul, hb, fixed_base, sub_self]
  obtain ⟨t, _, ht⟩ := SAV.PowAPI.desc J hN (Kbar K F).val _ h
  exact ⟨t, ht⟩

/-- For the division covers of draft Lemma 9.3 (`lem:fibre`), a point above an
inertia-invariant point is itself inertia invariant. The translation by any
inertia element is a constant torsion point with zero reduction. -/
theorem fixed_division_of_fixed_inertiaKernel (hN : 0 < N) (b : J.Point (Ω F))
    (hfix : ∀ τ ∈ inertiaKernel K F, J.map (τ.toAlgHom.restrictScalars K) (N • b) = N • b)
    (σ : Gal(Ω F / F)) (hσ : σ ∈ inertiaKernel K F) :
    J.map (σ.toAlgHom.restrictScalars K) b = b := by
  let S := MulAction.stabilizer Gal(Ω F / F) b
  have hn : Subgroup.normalClosure (inertiaSet K F) ≤ S := by
    rw [Subgroup.normalClosure, Subgroup.closure_le]
    intro ρ hρ
    have hr : ρ ∈ inertiaKernel K F :=
      Subgroup.le_topologicalClosure (Subgroup.normalClosure (inertiaSet K F))
        (Subgroup.subset_closure hρ)
    obtain ⟨τ, ⟨V, R, hV, u, hu, rfl⟩, hc⟩ := Group.mem_conjugatesOfSet_iff.mp hρ
    obtain ⟨γ, rfl⟩ := isConj_iff.mp hc
    let x := J.map (gal K γ⁻¹) b
    have htor : N • (J.map (gal K u.val) x - x) = 0 := by
      have h : J.map (gal K (γ * u.val * γ⁻¹)) (N • b) = N • b := hfix _ hr
      rw [act_mul, act_mul] at h
      rw [smul_sub, sub_eq_zero, ← map_nsmul]
      dsimp only [x]
      rw [← map_nsmul]
      have h' := congrArg (J.map (gal K γ⁻¹)) h
      rw [← act_mul, inv_mul_cancel, show gal K (1 : Gal(Ω F / F)) = AlgHom.id K _ from rfl,
        J.map_id] at h'
      exact h'
    have : IsAlgClosed (Kbar K F) := IsAlgClosure.isAlgClosed K
    obtain ⟨t, _, ht⟩ := SAV.PowAPI.desc J hN (Kbar K F).val _ htor
    rw [inertia_difference J hV u hu _ t ht, map_zero] at ht
    change J.map (gal K (γ * u.val * γ⁻¹)) b = b
    rw [act_mul, act_mul, sub_eq_zero.mp ht.symm, ← act_mul, mul_inv_cancel]
    exact J.map_id b
  exact Subgroup.topologicalClosure_minimal _ hn (closed_stabilizer J b) hσ

private theorem fixed_inertiaKernel (hN : 0 < N) (hb : N • b = J.map (base K F) a)
    (σ : Gal(Ω F / F)) (hσ : σ ∈ inertiaKernel K F) : J.map (gal K σ) b = b := by
  refine fixed_division_of_fixed_inertiaKernel J hN b (fun τ _ => ?_) σ hσ
  rw [hb, fixed_base]

-- A geometric lift fixes the constant difference between two division points.
private theorem act_mul_of_res_eq_one (hN : 0 < N) (hb : N • b = J.map (base K F) a)
    (σ τ : Gal(Ω F / F)) (hσ : res K F σ = 1) :
    J.map (gal K (σ * τ)) b = J.map (gal K τ) b - b + J.map (gal K σ) b := by
  obtain ⟨u, hu⟩ := constant_difference J hN hb τ
  have he : (gal K σ).comp (Kbar K F).val = (Kbar K F).val := by
    refine AlgHom.ext fun c => ?_
    change σ c = (c : Ω F)
    rw [← res_apply_coe K F σ c, hσ]
    rfl
  rw [act_mul, ← sub_eq_iff_eq_add, ← map_sub, ← hu, ← J.map_comp, he]

open scoped commutatorElement in
-- The two products agree on the division point (τ * σ)⁻¹ b.
private theorem fixed_commutator (hN : 0 < N) (hb : N • b = J.map (base K F) a)
    (σ τ : Gal(Ω F / F)) (hσ : res K F σ = 1) (hτ : res K F τ = 1) :
    J.map (gal K ⁅σ, τ⁆) b = b := by
  have hd := act_division J hb (τ * σ)⁻¹
  have hc : J.map (gal K (σ * τ)) (J.map (gal K (τ * σ)⁻¹) b) =
      J.map (gal K (τ * σ)) (J.map (gal K (τ * σ)⁻¹) b) := by
    rw [act_mul_of_res_eq_one J hN hd σ τ hσ, act_mul_of_res_eq_one J hN hd τ σ hτ]
    abel
  rw [commutatorElement_def, mul_assoc (σ * τ), ← mul_inv_rev, act_mul, hc,
    ← act_mul, mul_inv_cancel]
  exact J.map_id b

open scoped commutatorElement in
-- The stabilizer contains inertia, so its image in the quotient is closed.
private theorem fixed_closure_commutator (hN : 0 < N) (hb : N • b = J.map (base K F) a)
    (D : Subgroup (Pi1 K F)) (hD : ∀ σ : Gal(Ω F / F), (σ : Pi1 K F) ∈ D → res K F σ = 1)
    (ρ : Gal(Ω F / F))
    (hρ : (ρ : Pi1 K F) ∈ (⁅D, D⁆ : Subgroup (Pi1 K F)).topologicalClosure) :
    J.map (gal K ρ) b = b := by
  let S := MulAction.stabilizer Gal(Ω F / F) b
  let π := QuotientGroup.mk' (inertiaKernel K F)
  have he : (S.map π).comap π = S := by
    apply Subgroup.comap_map_eq_self
    rw [show π.ker = inertiaKernel K F from QuotientGroup.ker_mk' _]
    exact fun σ hσ => fixed_inertiaKernel J hN hb σ hσ
  have hclosed : IsClosed (S.map π : Set (Pi1 K F)) := by
    rw [← (QuotientGroup.isQuotientMap_mk (inertiaKernel K F)).isClosed_preimage]
    change IsClosed (↑((S.map π).comap π) : Set Gal(Ω F / F))
    rw [he]
    exact closed_stabilizer J b
  have hle : ⁅D, D⁆ ≤ S.map π := by
    refine Subgroup.commutator_le.mpr ?_
    intro x hx y hy
    obtain ⟨σ, rfl⟩ := QuotientGroup.mk'_surjective (inertiaKernel K F) x
    obtain ⟨τ, rfl⟩ := QuotientGroup.mk'_surjective (inertiaKernel K F) y
    exact ⟨⁅σ, τ⁆, fixed_commutator J hN hb σ τ (hD σ hx) (hD τ hy),
      map_commutatorElement π σ τ⟩
  change ρ ∈ S
  rw [← he]
  exact Subgroup.topologicalClosure_minimal _ hle hclosed hρ

-- Subtracting the two reductions cancels the common Kummer difference.
private theorem divide_specializations (hN : 0 < N) {Q : Place K F}
    {s t : GaloisSection K F} (hP : P.IsRational) (hQ : Q.IsRational)
    (hsP : IsPointSection K F P s) (htQ : IsPointSection K F Q t)
    (D : Subgroup (Pi1 K F)) (hD : ∀ σ : Gal(Ω F / F), (σ : Pi1 K F) ∈ D → res K F σ = 1)
    (h : ∀ g, s.toHom g * (t.toHom g)⁻¹ ∈ (⁅D, D⁆ : Subgroup (Pi1 K F)).topologicalClosure)
    {p q : J.Point K} (hp : Specializes a P p) (hq : Specializes a Q q) :
    ∃ z : J.Point K, N • z = p - q := by
  obtain ⟨WP, hWP, liftP⟩ := hsP
  obtain ⟨WQ, hWQ, liftQ⟩ := htQ
  obtain ⟨rP, cP, actP, specP⟩ := exists_reduction J hP hWP
  obtain ⟨rQ, cQ, actQ, specQ⟩ := exists_reduction J hQ hWQ
  obtain ⟨b, hb⟩ := SAV.PowAPI.surj J (Ω F) hN (J.map (base K F) a)
  change N • b = J.map (base K F) a at hb
  have hfix (g : GK K F) : J.map g.toAlgHom (rP b - rQ b) = rP b - rQ b := by
    obtain ⟨σ, hσ, eσ⟩ := liftP g
    obtain ⟨τ, hτ, eτ⟩ := liftQ g
    have hστ : (↑(σ * τ⁻¹) : Pi1 K F) ∈ (⁅D, D⁆ : Subgroup (Pi1 K F)).topologicalClosure := by
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, eσ, eτ]
      exact h g
    have he := fixed_closure_commutator J hN (act_division J hb τ) D hD _ hστ
    rw [← act_mul, inv_mul_cancel_right] at he
    obtain ⟨u, hu⟩ := constant_difference J hN hb σ
    have h₁ := congrArg rP hu
    rw [he] at hu
    have h₂ := congrArg rQ hu
    rw [cP, map_sub, actP σ hσ, s.isSection g σ eσ] at h₁
    rw [cQ, map_sub, actQ τ hτ, t.isSection g τ eτ] at h₂
    rw [map_sub, sub_eq_iff_eq_add.mp h₁.symm, sub_eq_iff_eq_add.mp h₂.symm]
    abel
  obtain ⟨z, hz⟩ := descent J _ hfix
  let i := Algebra.ofId K (Kbar K F)
  refine ⟨z, map_injective J i i.injective ?_⟩
  dsimp only [i]
  rw [map_nsmul, hz, smul_sub, ← map_nsmul, ← map_nsmul, hb,
    specP a p hp, specQ a q hq, map_sub]

end

-- Using Q as base point makes the second specialization zero at every level.
private theorem exists_divisible_class [CharZero K] (hF : IsCurveFunctionField K F)
    {P Q : Place K F} (hP : P.IsRational) (hQ : Q.IsRational) {s t : GaloisSection K F}
    (hs : IsPointSection K F P s) (ht : IsPointSection K F Q t)
    (D : Subgroup (Pi1 K F)) (hD : ∀ σ : Gal(Ω F / F), (σ : Pi1 K F) ∈ D → res K F σ = 1)
    (h : ∀ g, s.toHom g * (t.toHom g)⁻¹ ∈ (⁅D, D⁆ : Subgroup (Pi1 K F)).topologicalClosure) :
    ∃ (J : SAV.AbVar K) (cl : Divisor.degZero K F →+ J.Point K), Function.Surjective cl ∧
      (∀ D, cl D = 0 ↔ D.val ∈ Divisor.principals K F) ∧
      ∀ n : ℕ, 0 < n → ∃ y : J.Point K, n • y = cl (difference hP hQ) := by
  obtain ⟨J, cl, a, hsurj, hker, hspec⟩ := exists_abel_map_of_charZero hF hQ
  refine ⟨J, cl, hsurj, hker, fun n hn => ?_⟩
  have hz := divide_specializations J hn hP hQ hs ht D hD h (hspec P hP) (hspec Q hQ)
  have hzero : difference hQ hQ = 0 := Subtype.ext (sub_self _)
  rwa [hzero, map_zero, sub_zero] at hz

/-- **Abel test modulo closed geometric commutators.** Draft Lemma 9.3 (`lem:fibre`) and
Cor 9.4 (`cor:full`). If two point sections agree modulo the closed commutator subgroup
of a geometric subgroup `D`, their Abel difference is divisible at every positive level.
Under the divisibility criterion used in Lemma 8.1 (`lem:avoid`), it vanishes. -/
theorem principal_of_sections_mod_commutator [CharZero K] (hF : IsCurveFunctionField K F)
    {P Q : Place K F} (hP : P.IsRational) (hQ : Q.IsRational) {s t : GaloisSection K F}
    (hs : IsPointSection K F P s) (ht : IsPointSection K F Q t)
    (D : Subgroup (Pi1 K F)) (hD : ∀ σ : Gal(Ω F / F), (σ : Pi1 K F) ∈ D → res K F σ = 1)
    (h : ∀ g, s.toHom g * (t.toHom g)⁻¹ ∈ (⁅D, D⁆ : Subgroup (Pi1 K F)).topologicalClosure)
    (hdiv : ∀ (J : SAV.AbVar K) (x : J.Point K),
      (∀ n : ℕ, 0 < n → ∃ y : J.Point K, n • y = x) → x = 0) :
    Finsupp.single P (1 : ℤ) - Finsupp.single Q 1 ∈ Divisor.principals K F := by
  obtain ⟨J, cl, _, hker, hclass⟩ := exists_divisible_class hF hP hQ hs ht D hD h
  exact (hker (difference hP hQ)).mp (hdiv J _ hclass)

/-- For a function-field point of an abelian variety, two equivariant reductions into
the same algebraic closure agree if their lifts agree modulo closed geometric commutators.
This is the division-point comparison of draft Lemma 9.3 (`lem:fibre`) with an arbitrary
algebraic closure as the common target of the reductions. -/
theorem eq_reductions_of_mod_commutator [CharZero K] (J : SAV.AbVar K)
    {C : Type} [Field C] [Algebra K C]
    (a : J.Point F) (R S : J.Point (Ω F) →+ J.Point (AlgebraicClosure C))
    (hconst : ∀ x : J.Point (Kbar K F), R (J.map (Kbar K F).val x) = S (J.map (Kbar K F).val x))
    (D : Subgroup (Pi1 K F))
    (hD : ∀ σ : Gal(Ω F / F), (σ : Pi1 K F) ∈ D → res K F σ = 1)
    (heq : ∀ g : SAV.GK C, ∃ σ τ : Gal(Ω F / F),
      ((σ * τ⁻¹ : Gal(Ω F / F)) : Pi1 K F) ∈ (⁅D, D⁆ : Subgroup (Pi1 K F)).topologicalClosure ∧
        (∀ x, R (J.map (gal K σ) x) = J.act g (R x)) ∧
        ∀ x, S (J.map (gal K τ) x) = J.act g (S x))
    (hdiv : ∀ x : J.Point C, (∀ n : ℕ, 0 < n → ∃ y : J.Point C, n • y = x) → x = 0) :
    R (J.map (base K F) a) = S (J.map (base K F) a) := by
  let : CharZero C := charZero_of_injective_algebraMap (algebraMap K C).injective
  let A := J.map (base K F) a
  have hd (n : ℕ) (hn : 0 < n) :
      ∃ z : J.Point C, J.toGeom C (n • z) = R A - S A := by
    obtain ⟨b, hb⟩ := SAV.PowAPI.surj J (Ω F) hn A
    change n • b = J.map (base K F) a at hb
    have hfix (g : SAV.GK C) : J.act g (R b - S b) = R b - S b := by
      obtain ⟨σ, τ, hστ, hR, hS⟩ := heq g
      have h := fixed_closure_commutator J hn (act_division J hb τ) D hD _ hστ
      rw [← act_mul, inv_mul_cancel_right] at h
      obtain ⟨x, hx⟩ := constant_difference J hn hb σ
      have h₁ := congrArg R hx
      rw [h] at hx
      have h₂ := congrArg S hx
      rw [map_sub, hR] at h₁
      rw [map_sub, hS] at h₂
      rw [map_sub]
      exact sub_eq_sub_iff_sub_eq_sub.mp (h₁.symm.trans ((hconst x).trans h₂))
    obtain ⟨z, hz⟩ := J.descent _ hfix
    refine ⟨z, ?_⟩
    change J.toGeom C z = R b - S b at hz
    rw [map_nsmul, hz, smul_sub, ← map_nsmul, ← map_nsmul, hb]
  obtain ⟨z, hz⟩ := hd 1 Nat.one_pos
  rw [one_nsmul] at hz
  have hz0 : z = 0 := hdiv z fun n hn ↦ by
    obtain ⟨y, hy⟩ := hd n hn
    exact ⟨y, J.map_injective (SAV.toClosure K C) (hy.trans hz.symm)⟩
  apply sub_eq_zero.mp
  rw [← hz, hz0, map_zero]

open _root_.ValuationSubring in
/-- Two local valuation reductions of a generic abelian point agree if the points
of the division fibre see the same decomposition lifts. Here equality of the
lifts in the geometrically abelian quotient suffices. -/
theorem eq_reduce_of_mod_commutator [CharZero K] {C : Type} [Field C] [Algebra K C]
    (J : SAV.AbVar K) (a : J.Point F)
    {W Z : ValuationSubring (Ω F)} [Algebra K W] [IsScalarTower K W (Ω F)]
    [Algebra K Z] [IsScalarTower K Z (Ω F)]
    (r : W →ₐ[K] AlgebraicClosure C) (s : Z →ₐ[K] AlgebraicClosure C)
    (cW : Kbar K F →ₐ[K] W) (cZ : Kbar K F →ₐ[K] Z)
    (hcW : ∀ x, (cW x : Ω F) = x) (hcZ : ∀ x, (cZ x : Ω F) = x)
    (hconst : ∀ x, r (cW x) = s (cZ x))
    (D : Subgroup (Pi1 K F))
    (hD : ∀ σ : Gal(Ω F / F), (σ : Pi1 K F) ∈ D → res K F σ = 1)
    (heq : ∀ g : SAV.GK C, ∃ (σ : decompositionSubgroup F W) (τ : decompositionSubgroup F Z),
      ((σ.val * τ.val⁻¹ : Gal(Ω F / F)) : Pi1 K F) ∈ (⁅D, D⁆ : Subgroup (Pi1 K F)).topologicalClosure ∧
        (∀ x, r (σ • x) = g (r x)) ∧ ∀ x, s (τ • x) = g (s x))
    (hdiv : ∀ x : J.Point C, (∀ n : ℕ, 0 < n → ∃ y : J.Point C, n • y = x) → x = 0) :
    PointKummer.reduce J r (J.map (base K F) a) =
      PointKummer.reduce J s (J.map (base K F) a) := by
  refine eq_reductions_of_mod_commutator J a (reduce J r) (reduce J s) ?_ D hD ?_ hdiv
  · intro x
    have hW : (incl K W).comp cW = (Kbar K F).val := AlgHom.ext hcW
    have hZ : (incl K Z).comp cZ = (Kbar K F).val := AlgHom.ext hcZ
    have h : r.comp cW = s.comp cZ := AlgHom.ext hconst
    conv_lhs => rw [← hW, J.map_comp, reduce_map, ← J.map_comp]
    conv_rhs => rw [← hZ, J.map_comp, reduce_map, ← J.map_comp]
    rw [h]
  · intro g
    obtain ⟨σ, τ, hστ, hgσ, hgτ⟩ := heq g
    exact ⟨σ.val, τ.val, hστ, reduce_act J r σ _ hgσ, reduce_act J s τ _ hgτ⟩

end PointKummer

/-- **Kummer theory for two points with the same section.** Draft Cor 9.4 (`cor:full`), last
sentence. If one Galois section `s` is a point section for two rational places `P` and `Q`,
then for every `N ≥ 1` the class of `P - Q` is divisible by `N` in `Pic⁰(F/K)`: some
`P - Q - N E` is principal.

Take an `N`-division point of the generic Abel image based at `Q`. The inertia kernel
fixes it, so the two lifts of each `s g` act on it in the same way. Their common
translation is constant and cancels on subtracting the two reductions. The difference
therefore descends to a rational point of the Jacobian dividing the class of `P - Q`. -/
theorem exists_sub_nsmul_mem_principals_of_isPointSection [NumberField K]
    (hF : IsCurveFunctionField K F) (s : GaloisSection K F) {P Q : Place K F}
    (hP : P.IsRational) (hQ : Q.IsRational) (hsP : IsPointSection K F P s)
    (hsQ : IsPointSection K F Q s) (N : ℕ) (hN : 0 < N) :
    ∃ E : Divisor K F,
      Finsupp.single P 1 - Finsupp.single Q 1 - N • E ∈ Divisor.principals K F := by
  have hD (σ : Gal(Ω F / F)) (hσ : (σ : Pi1 K F) ∈ (⊥ : Subgroup (Pi1 K F))) :
      res K F σ = 1 := by
    rw [Subgroup.mem_bot, QuotientGroup.eq_one_iff] at hσ
    exact MonoidHom.mem_ker.mp (inertiaKernel_le_ker_res hσ)
  obtain ⟨J, cl, hsurj, hker, hclass⟩ :=
    PointKummer.exists_divisible_class hF hP hQ hsP hsQ ⊥ hD (fun g => by
      rw [mul_inv_cancel]
      exact one_mem _)
  obtain ⟨z, hz⟩ := hclass N hN
  obtain ⟨E, rfl⟩ := hsurj z
  refine ⟨E.val, (hker (PointKummer.difference hP hQ - N • E)).mp ?_⟩
  rw [map_sub, map_nsmul, hz, sub_self]

end SectionConjecture
