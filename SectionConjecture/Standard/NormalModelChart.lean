import SectionConjecture.Standard.BirationalLocalRing
import SectionConjecture.Standard.NormalModelComponents

/-!
# Affine charts of normal models

An affine open of a normal model of a curve is given by a subring `S` of the function field `F`
(`NormalModel.Chart`, `NormalModel.exists_chart`). A valuation ring `w` of `F` over `O` has its
centre in the chart if and only if it contains `S`, and the centre is then given by the prime ideal
of the nonunits of `w` in `S` (`Chart.of_centre`, `Chart.centre_eq`).
-/

noncomputable section

namespace SectionConjecture.SmoothProjCurve.NormalModel

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

variable {K : Type} [Field K] {O : ValuationSubring K} {X : SmoothProjCurve K}
  {F : Type} [Field F] [Algebra K F]

/-- A valuation ring that contains `O` and in which the maximal ideal of `O` consists of nonunits
lies over `O`. -/
theorem comap_eq_of_dominates {w : ValuationSubring F} (h : ∀ o : O, algebraMap K F o ∈ w)
    (h' : ∀ o ∈ maximalIdeal O, w.valuation (algebraMap K F o) < 1) :
    w.comap (algebraMap K F) = O := by
  refine le_antisymm (fun x hx => ?_) fun x hx => h ⟨x, hx⟩
  by_contra hxO
  have hx' : x⁻¹ ∈ O := (O.mem_or_inv_mem x).resolve_left hxO
  have hm : (⟨x⁻¹, hx'⟩ : O) ∈ maximalIdeal O := by
    intro hu
    obtain ⟨y, hy⟩ := hu.exists_right_inv
    have h1 : x⁻¹ * (y : K) = 1 := congrArg Subtype.val hy
    exact hxO (by rw [← inv_inv x, ← eq_inv_of_mul_eq_one_right h1]; exact y.2)
  have h1 := h' _ hm
  have h2 : w.valuation (algebraMap K F x) ≤ 1 := (w.valuation_le_one_iff _).mpr hx
  have h3 : x ≠ 0 := by
    rintro rfl
    exact hxO O.zero_mem
  have h4 : w.valuation (algebraMap K F x⁻¹) * w.valuation (algebraMap K F x) = 1 := by
    rw [← map_mul, ← map_mul, inv_mul_cancel₀ h3, map_one, map_one]
  exact (mul_lt_one_of_lt_of_le h1 h2).ne h4

/-- A valuation ring over `O` has at most one centre. -/
theorem centre_unique (𝒳 : X.NormalModel O) (η : SAV.spec K F ⟶ X.toOver) {w : ValuationSubring F}
    (hw : w.comap (algebraMap K F) = O) {l l' : Spec (.of w) ⟶ 𝒳.sch.left}
    (hl : Spec.map (CommRingCat.ofHom (algebraMap w F)) ≫ l = 𝒳.genericPoint η)
    (hl' : Spec.map (CommRingCat.ofHom (algebraMap w F)) ≫ l' = 𝒳.genericPoint η) : l = l' := by
  have : IsDominant (Spec.map (CommRingCat.ofHom (algebraMap w F))) :=
    ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical (algebraMap w F)).mpr
      (((RingHom.injective_iff_ker_eq_bot (algebraMap w F)).mp Subtype.val_injective).trans_le
        bot_le)⟩
  refine ext_of_isDominant_of_isSeparated 𝒳.sch.hom ?_
    (Spec.map (CommRingCat.ofHom (algebraMap w F))) (hl.trans hl'.symm)
  rw [𝒳.comp_hom_eq η hw hl, 𝒳.comp_hom_eq η hw hl']

/-- An affine chart `ι : Spec S → 𝒳` of a normal model, with `S` as a subring of the function field
`F` by `j`. -/
structure Chart (𝒳 : X.NormalModel O) (η : SAV.spec K F ⟶ X.toOver) (S : Type) [CommRing S]
    [Algebra O S] (ι : Spec (.of S) ⟶ 𝒳.sch.left) (j : S →+* F) : Prop where
  finiteType : Algebra.FiniteType O S
  isOpenImmersion : IsOpenImmersion ι
  comp_hom : ι ≫ 𝒳.sch.hom = Spec.map (CommRingCat.ofHom (algebraMap O S))
  comp_eq : Spec.map (CommRingCat.ofHom j) ≫ ι = 𝒳.genericPoint η
  injective : Function.Injective j
  exists_div : ∀ x : F, ∃ f g, j g ≠ 0 ∧ x = j f / j g
  isIntegrallyClosed : ∀ (p : Ideal S) [p.IsPrime], IsIntegrallyClosed (Localization.AtPrime p)

/-- Every point of a normal model lies in an affine chart. -/
theorem exists_chart (𝒳 : X.NormalModel O) (η : SAV.spec K F ⟶ X.toOver)
    [IsDiscreteValuationRing O] (hη : Flat η.left ∧ Mono η.left) (y : 𝒳.sch.left) :
    ∃ (S : Type) (_ : CommRing S) (_ : Algebra O S) (ι : Spec (.of S) ⟶ 𝒳.sch.left) (j : S →+* F)
      (p : PrimeSpectrum S), Chart 𝒳 η S ι j ∧ ι p = y := by
  obtain ⟨_, _⟩ := hη
  let Y := 𝒳.sch.left
  obtain ⟨U, hU, hyU, -⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top y)
  let S := Γ(Y, U)
  have : Nonempty U := ⟨⟨y, hyU⟩⟩
  obtain ⟨c, hc⟩ := Spec.map_surjective (hU.fromSpec ≫ 𝒳.sch.hom)
  let : Algebra O S := c.hom.toAlgebra
  have hft : Algebra.FiniteType O S := by
    have h : LocallyOfFiniteType (Spec.map c) := hc ▸ inferInstance
    exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp h
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap O K))) :=
    TauCeti.isOpenImmersion_Spec_map_fractionRing O K
  let i := pullback.fst 𝒳.sch.hom (Spec.map (CommRingCat.ofHom (algebraMap O K)))
  have hi : IsOpenImmersion i := inferInstance
  have he : IsIso 𝒳.generic.inv.left :=
    inferInstanceAs (IsIso ((Over.forget _).map 𝒳.generic.inv))
  let g := 𝒳.genericPoint η
  have : Flat g := inferInstanceAs (Flat (η.left ≫ (𝒳.generic.inv.left ≫ i :)))
  have : Mono g := inferInstanceAs (Mono (η.left ≫ (𝒳.generic.inv.left ≫ i :)))
  have hξ := SpecialFibreStalk.base_closedPoint_eq_genericPoint g
  have hξU : g (closedPoint F) ∈ U :=
    (hξ ▸ (genericPoint_spec Y).specializes (Set.mem_univ y) :
      g (closedPoint F) ⤳ y).mem_open U.2 hyU
  let ψ := Scheme.stalkClosedPointTo g
  have hψ : Function.Bijective ψ := SpecialFibreStalk.bijective_of_mono _ hξ ψ (by
    rw [Scheme.Spec_stalkClosedPointTo_fromSpecStalk]
    infer_instance)
  let j : S ⟶ .of F := Y.presheaf.germ U _ hξU ≫ ψ
  have hj : Spec.map j ≫ hU.fromSpec = g := by
    have h1 : Spec.map (Y.presheaf.germ U _ hξU) ≫ hU.fromSpec = Y.fromSpecStalk _ :=
      hU.fromSpecStalk_eq_fromSpecStalk hξU
    rw [Spec.map_comp, Category.assoc, h1, Scheme.Spec_stalkClosedPointTo_fromSpecStalk]
  let : Algebra S (Y.presheaf.stalk (g (closedPoint F))) := (Y.presheaf.germ U _ hξU).hom.toAlgebra
  have hloc : IsLocalization (hU.primeIdealOf ⟨_, hξU⟩).asIdeal.primeCompl
    (Y.presheaf.stalk (g (closedPoint F))) := hU.isLocalization_stalk ⟨_, hξU⟩
  refine ⟨S, inferInstance, inferInstance, hU.fromSpec, j.hom, hU.primeIdealOf ⟨y, hyU⟩,
    ⟨hft, inferInstance, hc.symm, hj, ?_, fun x => ?_, fun p hp => ?_⟩, ?_⟩
  · exact hψ.1.comp (germ_injective_of_isIntegral Y _ hξU)
  · obtain ⟨z, rfl⟩ := hψ.2 x
    obtain ⟨⟨s, t⟩, hst⟩ :=
      IsLocalization.surj (hU.primeIdealOf ⟨_, hξU⟩).asIdeal.primeCompl z
    have ht : ψ.hom ((Y.presheaf.germ U _ hξU).hom t) ≠ 0 :=
      ((IsLocalization.map_units (Y.presheaf.stalk (g (closedPoint F))) t).map ψ.hom).ne_zero
    refine ⟨s, t, ht, ?_⟩
    refine (eq_div_iff (show j.hom t ≠ 0 from ht)).mpr ?_
    exact (map_mul ψ.hom _ _).symm.trans (congrArg ψ.hom hst)
  · let q : ↥(Spec (.of S)) := (⟨p, hp⟩ : PrimeSpectrum S)
    let e₁ := (asIso (hU.fromSpec.stalkMap q)).commRingCatIsoToRingEquiv
    let e₂ := StructureSheaf.stalkIso S (⟨p, hp⟩ : PrimeSpectrum S)
    exact IsIntegrallyClosed.of_equiv (e₁.trans e₂.symm.toRingEquiv)
  · exact hU.fromSpec_primeIdealOf ⟨y, hyU⟩

namespace Chart

variable {𝒳 : X.NormalModel O} {η : SAV.spec K F ⟶ X.toOver} {S : Type} [CommRing S]
  [Algebra O S] {ι : Spec (.of S) ⟶ 𝒳.sch.left} {j : S →+* F} (h : Chart 𝒳 η S ι j)
include h

/-- The embedding of `S` in `F` is compatible with the structure maps from `O`. -/
theorem apply_algebraMap (o : O) : j (algebraMap O S o) = algebraMap K F o := by
  have h1 : Spec.map (CommRingCat.ofHom (algebraMap O S) ≫ CommRingCat.ofHom j) =
      Spec.map (CommRingCat.ofHom ((algebraMap K F).comp (algebraMap O K))) := by
    rw [Spec.map_comp, ← h.comp_hom, ← Category.assoc, h.comp_eq, 𝒳.genericPoint_comp_hom]
  exact congrArg (fun f => f.hom o) (Spec.map_injective h1)

/-- If the centre of `w` lies in the chart, then `w` contains `S`, and the centre is given by the
prime ideal of the nonunits of `w` in `S`. -/
theorem of_centre {w : ValuationSubring F} (l : Spec (.of w) ⟶ 𝒳.sch.left)
    (hl : Spec.map (CommRingCat.ofHom (algebraMap w F)) ≫ l = 𝒳.genericPoint η)
    {p : PrimeSpectrum S} (hp : ι p = l (closedPoint w)) :
    (∀ s, j s ∈ w) ∧ ∀ s, w.valuation (j s) < 1 ↔ s ∈ p.asIdeal := by
  have := h.isOpenImmersion
  have hr : Set.range l ⊆ Set.range ι := by
    rintro _ ⟨z, rfl⟩
    have h1 : l z ⤳ l (closedPoint w) := (specializes_closedPoint z).map l.continuous
    exact h1.mem_open ι.isOpenEmbedding.isOpen_range ⟨p, hp⟩
  obtain ⟨a, ha⟩ := Spec.map_surjective (IsOpenImmersion.lift ι l hr)
  have hal : Spec.map a ≫ ι = l := by rw [ha, IsOpenImmersion.lift_fac]
  have haj : a ≫ CommRingCat.ofHom (algebraMap w F) = CommRingCat.ofHom j := by
    apply Spec.map_injective
    rw [← cancel_mono ι, Spec.map_comp, Category.assoc, hal, hl, h.comp_eq]
  have haj' (s : S) : ((a.hom s : w) : F) = j s := congrArg (fun f => f.hom s) haj
  have hap : Spec.map a (closedPoint w) = p :=
    ι.isOpenEmbedding.injective ((congrArg (fun f => f (closedPoint w)) hal).trans hp.symm)
  refine ⟨fun s => haj' s ▸ (a.hom s).2, fun s => ?_⟩
  rw [← haj', ← w.valuation_lt_one_iff]
  exact (congrArg (s ∈ ·) (congrArg PrimeSpectrum.asIdeal hap)).to_iff

/-- If `w` contains `S`, then its centre is the point of the chart given by the prime ideal of the
nonunits of `w` in `S`. -/
theorem centre_eq {w : ValuationSubring F} (hw : w.comap (algebraMap K F) = O)
    (hSw : ∀ s, j s ∈ w) {p : PrimeSpectrum S} (hp : ∀ s, w.valuation (j s) < 1 ↔ s ∈ p.asIdeal)
    {l : Spec (.of w) ⟶ 𝒳.sch.left}
    (hl : Spec.map (CommRingCat.ofHom (algebraMap w F)) ≫ l = 𝒳.genericPoint η) :
    l (closedPoint w) = ι p := by
  let a : S →+* w := j.codRestrict w.toSubring hSw
  have h1 : Spec.map (CommRingCat.ofHom (algebraMap w F)) ≫ Spec.map (CommRingCat.ofHom a) ≫ ι =
      𝒳.genericPoint η := by
    rw [← Category.assoc, ← Spec.map_comp, ← h.comp_eq]
    rfl
  rw [𝒳.centre_unique η hw hl h1]
  change ι (PrimeSpectrum.comap a (closedPoint w)) = ι p
  congr 1
  refine PrimeSpectrum.ext (Ideal.ext fun s => ?_)
  rw [← hp]
  exact w.valuation_lt_one_iff (a s)

omit h [Algebra O S] in
/-- The prime ideal of the nonunits of `w` in `S`. -/
theorem exists_prime {w : ValuationSubring F}
    (hSw : ∀ s, j s ∈ w) : ∃ p : PrimeSpectrum S, ∀ s, w.valuation (j s) < 1 ↔ s ∈ p.asIdeal :=
  ⟨PrimeSpectrum.comap (j.codRestrict w.toSubring hSw) (closedPoint w),
    fun s => (w.valuation_lt_one_iff ⟨j s, hSw s⟩).symm⟩

/-- A point of the chart lies in the special fibre if and only if its prime ideal contains the
maximal ideal of `O`. -/
theorem base_eq_iff {p : PrimeSpectrum S} :
    𝒳.sch.hom.base (ι p) = closedPoint O ↔ ∀ o ∈ maximalIdeal O, algebraMap O S o ∈ p.asIdeal := by
  have h1 : 𝒳.sch.hom.base (ι p) = PrimeSpectrum.comap (algebraMap O S) p :=
    congrArg (fun f => f p) h.comp_hom
  rw [h1]
  constructor
  · intro h2 o ho
    exact (congrArg PrimeSpectrum.asIdeal h2).ge ho
  · intro h2
    exact PrimeSpectrum.ext ((maximalIdeal.isMaximal O).eq_of_le
      (Ideal.comap_ne_top _ p.2.ne_top) h2).symm

/-- Specializations of points of the chart are inclusions of prime ideals. -/
theorem specializes_iff {p q : PrimeSpectrum S} : ι p ⤳ ι q ↔ p.asIdeal ≤ q.asIdeal := by
  have := h.isOpenImmersion
  exact ι.isOpenEmbedding.isInducing.specializes_iff.trans
    (PrimeSpectrum.le_iff_specializes p q).symm

/-- The chart is injective on points. -/
theorem apply_inj {p q : PrimeSpectrum S} (hpq : ι p = ι q) : p = q :=
  have := h.isOpenImmersion
  ι.isOpenEmbedding.injective hpq

/-- The ideal of a closed point is maximal. -/
theorem isMaximal {p : PrimeSpectrum S} (hp : IsClosed {ι p}) : p.asIdeal.IsMaximal := by
  have := h.isOpenImmersion
  refine (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mp ?_
  have h1 : ({p} : Set (PrimeSpectrum S)) = ι ⁻¹' {ι p} :=
    Set.ext fun z => ⟨fun hz => congrArg ι hz, fun hz => h.apply_inj hz⟩
  rw [h1]
  exact hp.preimage ι.continuous

/-- An element of `F` integral over `S` lies in the localization of `S` at every prime ideal. -/
theorem exists_mul_eq_of_isIntegralElem {z : F} (hz : j.IsIntegralElem z) (p : Ideal S)
    [p.IsPrime] : ∃ a s, s ∉ p ∧ z * j s = j a := by
  have := h.isIntegrallyClosed p
  have hS : IsDomain S := h.injective.isDomain j
  let : Algebra S F := j.toAlgebra
  have : FaithfulSMul S F := (faithfulSMul_iff_algebraMap_injective S F).mpr h.injective
  have hfr : IsFractionRing S F := by
    refine IsFractionRing.of_field S F fun x => ?_
    obtain ⟨f, g, -, hx⟩ := h.exists_div x
    exact ⟨f, g, hx⟩
  let L := Localization.AtPrime p
  have hu (s : p.primeCompl) : IsUnit (j s) := by
    refine isUnit_iff_ne_zero.mpr fun h0 => s.2 ?_
    rw [(map_eq_zero_iff j h.injective).mp h0]
    exact zero_mem _
  let : Algebra L F := (IsLocalization.lift hu).toAlgebra
  have : IsScalarTower S L F := .of_algebraMap_eq fun s => (IsLocalization.lift_eq hu s).symm
  have : IsFractionRing L F :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization p.primeCompl L F
  have hz' : IsIntegral S z := hz
  obtain ⟨c, hc⟩ := IsIntegrallyClosed.isIntegral_iff.mp (hz'.tower_top (A := L))
  obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq p.primeCompl c
  refine ⟨a, s, s.2, ?_⟩
  have h1 := congrArg (algebraMap L F) (IsLocalization.mk'_spec L a s)
  rw [map_mul, hc, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply] at h1
  exact h1

end Chart

/-- A valuation ring over `O` centred at the generic point of a component is the valuation of the
component. -/
theorem isComponentValuation_of_centre [IsDiscreteValuationRing O] (𝒳 : X.NormalModel O)
    (η : SAV.spec K F ⟶ X.toOver) (hη : Flat η.left ∧ Mono η.left) {w : ValuationSubring F}
    {l : Spec (.of w) ⟶ 𝒳.sch.left}
    (hl : Spec.map (CommRingCat.ofHom (algebraMap w F)) ≫ l = 𝒳.genericPoint η)
    (h : 𝒳.IsComponentPoint (l (closedPoint w))) :
    𝒳.IsComponentValuation η w (l (closedPoint w)) := by
  obtain ⟨v, -, hv⟩ := 𝒳.exists_isComponentValuation η hη _ h
  have hwv : w = v := hv.eq_of_center 𝒳 l hl rfl
  generalize l (closedPoint w) = ξ at hv
  exact hwv ▸ hv

/-- The centre of a component valuation is the generic point of the component. -/
theorem IsComponentValuation.centre_eq {𝒳 : X.NormalModel O} {η : SAV.spec K F ⟶ X.toOver}
    {w : ValuationSubring F} {ξ : 𝒳.sch.left} (h : 𝒳.IsComponentValuation η w ξ)
    (hw : w.comap (algebraMap K F) = O) {l : Spec (.of w) ⟶ 𝒳.sch.left}
    (hl : Spec.map (CommRingCat.ofHom (algebraMap w F)) ≫ l = 𝒳.genericPoint η) :
    l (closedPoint w) = ξ := by
  obtain ⟨-, φ, hφ, rfl, -⟩ := h
  rw [𝒳.centre_unique η hw hl hφ]

end SectionConjecture.SmoothProjCurve.NormalModel
