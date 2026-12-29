import SectionConjecture.Foundations.CurveNormalModel
import SectionConjecture.Curves.Places
import SectionConjecture.Standard.CurveNormalModelUniqueness
import TauCeti.RingTheory.Valuation.Approximation

/-!
# A normal model dominating finitely many (the split of N1j)

N1j (`SmoothProjCurve.NormalModel.exists_join`, #2236, `Standard/CurveNormalModels.lean`) says
that valuations of components of the special fibres of finitely many normal models of a curve `X`
over a discrete valuation ring `O` are valuations of components of a single normal model. It
splits into a construction and a local argument:

* N1j.1 `NormalModel.exists_dominating`: finitely many normal models are dominated by a single
  one, through morphisms over `O` compatible with the generic points;
* N1j.2 `NormalModel.exists_isComponentValuation_of_hom` (proved): the valuation of a component
  of a normal model is the valuation of a component of every normal model dominating it.

The second step uses the valuative criteria of properness and separatedness, and the generizations
of a point as the primes of its local ring; no dimension theory is needed.
-/

noncomputable section

namespace SectionConjecture.SmoothProjCurve

open AlgebraicGeometry CategoryTheory IsLocalRing

variable {K : Type} [Field K] {O : ValuationSubring K} {X : SmoothProjCurve K}
  {F : Type} [Field F] [Algebra K F]

/-- Weak approximation realizes prescribed residues at a finite set of discrete valuation
subrings of a field. We apply `Valuation.exists_forall_sub_lt` to the normalized valuations,
with error strictly less than one at every place. -/
theorem exists_residue_eq_of_finite {F : Type} [Field F] {s : Set (ValuationSubring F)}
    (hs : s.Finite) (hd : ∀ v ∈ s, IsDiscreteValuationRing v)
    (a : ∀ v : s, ResidueField v.val) :
    ∃ f : F, ∀ v : s, ∃ hfv : f ∈ v.val, residue v.val ⟨f, hfv⟩ = a v := by
  let : Finite s := hs.to_subtype
  let : ∀ v : s, IsDiscreteValuationRing ↥v.val := fun v ↦ hd v.val v.prop
  let w (v : s) := (IsDiscreteValuationRing.maximalIdeal ↥v.val).valuation F
  have hw (v : s) : (w v).valuationSubring = v.val := by
    ext x
    change w v x ≤ 1 ↔ x ∈ v.val
    constructor
    · intro hx
      obtain ⟨y, rfl⟩ :=
        IsDiscreteValuationRing.exists_lift_of_le_one (A := ↥v.val) (K := F) hx
      exact y.prop
    · intro hx
      exact (IsDiscreteValuationRing.maximalIdeal ↥v.val).valuation_le_one (K := F) ⟨x, hx⟩
  have hnon (v : s) : (w v).IsNontrivial := by
    change ((IsDiscreteValuationRing.maximalIdeal ↥v.val).valuation F).IsNontrivial
    infer_instance
  have hinequiv : Pairwise fun i j ↦ ¬(w i).IsEquiv (w j) := by
    intro i j hij he
    have e := (Valuation.isEquiv_iff_valuationSubring (w i) (w j)).mp he
    rw [hw i, hw j] at e
    exact hij (Subtype.ext e)
  choose b hb using fun v : s ↦ residue_surjective (a v)
  obtain ⟨f, hf⟩ :=
    Valuation.exists_forall_sub_lt w hnon hinequiv (fun v ↦ (b v : F)) (fun _ ↦ 1)
      (fun _ ↦ one_ne_zero)
  refine ⟨f, fun v ↦ ?_⟩
  obtain ⟨z, hz⟩ := IsDiscreteValuationRing.exists_lift_of_le_one (A := ↥v.val) (K := F)
    (hf v).le
  have hzM : z ∈ maximalIdeal ↥v.val := by
    apply ((IsDiscreteValuationRing.maximalIdeal ↥v.val).valuation_lt_one_iff_mem (K := F) z).mp
    change w v (algebraMap ↥v.val F z) < 1
    rw [hz]
    exact hf v
  have hzf : ((z + b v : ↥v.val) : F) = f := by
    change algebraMap ↥v.val F (z + b v) = f
    rw [map_add, hz, ValuationSubring.algebraMap_apply, sub_add_cancel]
  have hfv : f ∈ v.val := hzf ▸ (z + b v).prop
  refine ⟨hfv, ?_⟩
  rw [show (⟨f, hfv⟩ : ↥v.val) = z + b v from Subtype.ext hzf.symm,
    map_add, (residue_eq_zero_iff z).mpr hzM, zero_add, hb]

/-- A finite family of divisorial valuations occurs among the components of a single normal
model (the common-model step N1j.1, cf. Rüth, *Models of Curves and Valuations*, Chapter 3).
Weak approximation gives a single function with transcendental residue at every chosen
valuation. Normalizing the projective line in the curve through this function realizes
each valuation in the same affine chart. -/
theorem exists_normalModel_of_finite_valuations [CharZero K] [IsDiscreteValuationRing O]
    (η : SAV.spec K F ⟶ X.toOver) (hη : Flat η.left ∧ Mono η.left)
    (hF : IsCurveFunctionField K F) {s : Set (ValuationSubring F)} (hs : s.Finite)
    (hv : ∀ v ∈ s, v.comap (algebraMap K F) = O)
    (hκ : ∀ v (h : v ∈ s), letI := FundamentalInequality.residueAlgebra (hv v h)
      TauCeti.IsFunctionField (ResidueField O) (ResidueField v)) :
    ∃ 𝒴 : X.NormalModel O, ∀ v ∈ s, ∃ ξ, 𝒴.IsComponentValuation η v ξ := by
  classical
  let _ : Algebra O F := ((algebraMap K F).comp (algebraMap O K)).toAlgebra
  have : IsScalarTower O K F := .of_algebraMap_eq fun _ => rfl
  by_cases hne : s.Nonempty
  swap
  · obtain ⟨f, hf, _⟩ := hF.isFunctionField.exists_finite
    obtain ⟨𝒴, _, _, _⟩ := exists_normalModel_integralClosure (O := O) η hη hF f hf
    exact ⟨𝒴, fun v hvs => (hne ⟨v, hvs⟩).elim⟩
  have hchoice (v : s) : ∃ x : ResidueField v.val,
      letI := FundamentalInequality.residueAlgebra (hv v.val v.property)
      Transcendental (ResidueField O) x := by
    let _ := FundamentalInequality.residueAlgebra (hv v.val v.property)
    exact (hκ v.val v.property).exists_transcendental
  choose a ha using hchoice
  have hd (v : ValuationSubring F) (hvs : v ∈ s) : IsDiscreteValuationRing v := by
    obtain ⟨⟨t, htv⟩, ht⟩ := residue_surjective (a ⟨v, hvs⟩)
    have htr := ha ⟨v, hvs⟩
    rw [← ht] at htr
    exact (ValuationSubring.eq_localization_integralClosure hF v (hv v hvs) t htv htr).2.1
  obtain ⟨f, hres⟩ := exists_residue_eq_of_finite hs hd a
  have htrans (v : s) : ∃ hfv : f ∈ v.val,
      letI := FundamentalInequality.residueAlgebra (hv v.val v.property)
      Transcendental (ResidueField O) (residue v.val ⟨f, hfv⟩) := by
    obtain ⟨hfv, hresv⟩ := hres v
    refine ⟨hfv, ?_⟩
    rw [hresv]
    exact ha v
  choose hfv htr using htrans
  have hloc (v : s) := ValuationSubring.eq_localization_integralClosure hF v.val
    (hv v.val v.property) f (hfv v) (htr v)
  obtain ⟨v, hvs⟩ := hne
  obtain ⟨𝒴, ι, _, hι⟩ :=
    exists_normalModel_integralClosure (O := O) η hη hF f (hloc ⟨v, hvs⟩).1
  refine ⟨𝒴, fun w hws => ?_⟩
  obtain ⟨_, _, hA, hlocw⟩ := hloc ⟨w, hws⟩
  exact 𝒴.isComponentValuation_of_chart η w (hv w hws)
    (integralClosure (Algebra.adjoin O {f}) F).toSubring ι hι hA hlocw

/-- **Standard result.** (N1j.1 of the split of S1, #1977.) Let `O` be a discrete valuation ring
of a field `K` of characteristic `0` and `X` a smooth projective curve over `K` with function
field `F` (through the flat monomorphism `η`). Finitely many normal models `𝒳_i` of `X` over `O`
are dominated by a single normal model `𝒴`: there are morphisms `p_i : 𝒴 → 𝒳_i` over `O`,
compatible with the generic points `Spec F → 𝒴` and `Spec F → 𝒳_i`. For no models at all, this
is the existence of a normal model.

Proof in the literature. The identifications of the generic fibres with `X` give a morphism from
`X` to the fibre product `𝒫` of the `𝒳_i` over `O`: the diagonal `X → X^n`, a closed immersion
into the generic fibre of `𝒫`. Let `𝒵` be the closure of its image, an integral closed subscheme of
`𝒫` with generic fibre `X`, and `𝒴` the normalization of `𝒵`. It is finite over `𝒵`, as `O` is a
discrete valuation ring with fraction field of characteristic `0`, hence excellent
(A. Grothendieck, J. Dieudonné, EGA IV₂, Scholie 7.8.3), so `𝒴` is projective over `O`. It is
integral and normal, flat over `O` as it dominates `Spec O`, and its generic fibre is the
normalization of `X`, that is `X`. The projections `p_i : 𝒴 → 𝒵 → 𝒳_i` restrict to the identity
of `X` on the generic fibres, so they are compatible with the generic points. For no models, take
for `𝒵` the closure in `ℙⁿ_O` of `X ⊆ ℙⁿ_K`. See Q. Liu, *Algebraic Geometry and Arithmetic
Curves*, Oxford, 2002, §8.3, Proposition 3.4 and Exercise 3.4; J. Rüth, *Models of curves and
valuations*, PhD thesis, Ulm, 2014, Chapter 3.

Here we use the valuation description (Rüth, Chapter 3). The union of the sets of component
valuations is finite. We realize it on one normal model by weak approximation and normalization
of the projective line, and apply `NormalModel.exists_hom_of_isComponentValuation` to each
model in the family. -/
theorem NormalModel.exists_dominating [CharZero K] [IsDiscreteValuationRing O]
    (η : SAV.spec K F ⟶ X.toOver) (hη : Flat η.left ∧ Mono η.left)
    (hF : IsCurveFunctionField K F) {ι : Type} [Finite ι] (𝒳 : ι → X.NormalModel O) :
    ∃ (𝒴 : X.NormalModel O) (p : ∀ i, 𝒴.sch ⟶ (𝒳 i).sch),
      ∀ i, 𝒴.genericPoint η ≫ (p i).left = (𝒳 i).genericPoint η := by
  let s := ⋃ i, {v : ValuationSubring F | ∃ ξ, (𝒳 i).IsComponentValuation η v ξ}
  have hs : s.Finite :=
    Set.finite_iUnion fun i ↦ (𝒳 i).finite_setOf_isComponentValuation η
  have hv (v) (h : v ∈ s) : v.comap (algebraMap K F) = O := by
    obtain ⟨i, ξ, hξ⟩ := Set.mem_iUnion.mp h
    obtain ⟨w, hw, hwξ⟩ := (𝒳 i).exists_isComponentValuation η hη ξ hξ.1
    rw [hwξ.eq (𝒳 i) hξ, hw]
  have hκ (v) (h : v ∈ s) : letI := FundamentalInequality.residueAlgebra (hv v h)
      TauCeti.IsFunctionField (ResidueField O) (ResidueField v) := by
    obtain ⟨i, ξ, hξ⟩ := Set.mem_iUnion.mp h
    exact (𝒳 i).isFunctionField_residueField η hη (hv v h) hξ
  obtain ⟨𝒴, h𝒴⟩ := exists_normalModel_of_finite_valuations η hη hF hs hv hκ
  choose p hp using fun i ↦ 𝒴.exists_hom_of_isComponentValuation (𝒳 i) η hη
    (fun v h ↦ h𝒴 v (Set.mem_iUnion.mpr ⟨i, h⟩))
  exact ⟨𝒴, p, hp⟩

namespace NormalModel

/-- If `η` is flat, the generic point `Spec F → 𝒳` of a normal model maps the point of `Spec F`
to the generic point of `𝒳`. -/
theorem genericPoint_apply (𝒳 : X.NormalModel O) (η : SAV.spec K F ⟶ X.toOver)
    (hη : Flat η.left) (x : Spec (.of F)) :
    𝒳.genericPoint η x = _root_.genericPoint 𝒳.sch.left := by
  have := 𝒳.flat_genericPoint η hη
  obtain ⟨x', -, hx'⟩ := Flat.generalizingMap (𝒳.genericPoint η)
    (genericPoint_specializes (𝒳.genericPoint η x))
  rwa [Subsingleton.elim x' x] at hx'

/-- **Component valuations pull back along a dominating morphism** (N1j.2 of the split of S1,
#1977). Let `p : 𝒴 → 𝒳` be a morphism over `O` of normal models of `X`, compatible with the
generic points `Spec F → 𝒴` and `Spec F → 𝒳`, where `η` is flat. If `v` is the valuation of a
component of the special fibre of `𝒳`, it is the valuation of a component of the special fibre
of `𝒴`.

The morphism `φ : Spec v → 𝒳` lifts to `ψ : Spec v → 𝒴` by the valuative criterion of properness,
and `ψ ≫ p = φ` by the valuative criterion of separatedness. As `ψ` maps the generic point of
`Spec v` to that of `𝒴`, its stalk map at the closed point is injective; the stalk map of `φ` is an
isomorphism, so both the stalk map of `ψ` and that of `p` are. Then `p` is injective on the
generizations of `ζ = ψ(𝔪_v)`, which makes `ζ` a component point as `p(ζ)` is one. -/
theorem exists_isComponentValuation_of_hom {𝒳 𝒴 : X.NormalModel O}
    (η : SAV.spec K F ⟶ X.toOver) (hη : Flat η.left) (p : 𝒴.sch ⟶ 𝒳.sch)
    (hp : 𝒴.genericPoint η ≫ p.left = 𝒳.genericPoint η) {v : ValuationSubring F}
    {ξ : 𝒳.sch.left} (h : 𝒳.IsComponentValuation η v ξ) :
    ∃ ζ, 𝒴.IsComponentValuation η v ζ := by
  obtain ⟨hξ, φ, hφ, rfl, hiso⟩ := h
  -- `φ` followed by `𝒳 → Spec O` lifts to `ψ : Spec v → 𝒴`, as `𝒴` is proper over `O` ...
  obtain ⟨ψ, hψ₁, hψ₂⟩ : ∃ ψ : Spec (.of v) ⟶ 𝒴.sch.left,
      Spec.map (CommRingCat.ofHom (algebraMap v F)) ≫ ψ = 𝒴.genericPoint η ∧
        ψ ≫ 𝒴.sch.hom = φ ≫ 𝒳.sch.hom := by
    have hex : ValuativeCriterion.Existence 𝒴.sch.hom :=
      (UniversallyClosed.eq_valuativeCriterion ▸ (inferInstance : UniversallyClosed 𝒴.sch.hom)).1
    let sq : ValuativeCommSq 𝒴.sch.hom :=
      { R := v
        K := F
        i₁ := 𝒴.genericPoint η
        i₂ := φ ≫ 𝒳.sch.hom
        commSq := ⟨by rw [reassoc_of% hφ, ← hp, Category.assoc, Over.w p]⟩ }
    obtain ⟨ψ, hψ₁, hψ₂⟩ := (hex sq).exists_lift
    exact ⟨ψ, hψ₁, hψ₂⟩
  -- ... and `ψ ≫ p = φ`, as `𝒳` is separated over `O`
  obtain rfl : ψ ≫ p.left = φ := by
    let sq : ValuativeCommSq 𝒳.sch.hom :=
      { R := v
        K := F
        i₁ := 𝒳.genericPoint η
        i₂ := φ ≫ 𝒳.sch.hom
        commSq := ⟨by rw [← hφ, Category.assoc]⟩ }
    have := IsSeparated.valuativeCriterion 𝒳.sch.hom sq
    exact congrArg CommSq.LiftStruct.l (Subsingleton.elim (α := sq.commSq.LiftStruct)
      ⟨ψ ≫ p.left, by rw [← Category.assoc, hψ₁, hp], by rw [Category.assoc, Over.w p, hψ₂]⟩
      ⟨_, hφ, rfl⟩)
  have hiso' : IsIso (p.left.stalkMap (ψ (closedPoint v)) ≫ ψ.stalkMap (closedPoint v)) :=
    (congrArg (fun t ↦ IsIso t) (Scheme.Hom.stalkMap_comp ψ p.left (closedPoint v))).mp hiso
  have hξ' : 𝒳.IsComponentPoint (p.left (ψ (closedPoint v))) := hξ
  -- `𝒪_{𝒴,ζ} → v → F` is injective: it is the generic point of `𝒴` through `Spec 𝒪_{𝒴,ζ}`
  have hb : Function.Injective (Scheme.stalkClosedPointTo ψ).hom := by
    let g := Scheme.stalkClosedPointTo ψ ≫ CommRingCat.ofHom (algebraMap v F)
    have hfac : Spec.map g ≫ 𝒴.sch.left.fromSpecStalk (ψ (closedPoint v)) =
        𝒴.genericPoint η := by
      rw [Spec.map_comp, Category.assoc, Scheme.Spec_stalkClosedPointTo_fromSpecStalk, hψ₁]
    have hpt : 𝒴.sch.left.fromSpecStalk (ψ (closedPoint v)) (Spec.map g (closedPoint F)) =
        _root_.genericPoint 𝒴.sch.left :=
      (congrArg (fun f ↦ f (closedPoint F)) hfac).trans (genericPoint_apply 𝒴 η hη _)
    let b : PrimeSpectrum (𝒴.sch.left.presheaf.stalk (ψ (closedPoint v))) :=
      ⟨⊥, Ideal.isPrime_bot⟩
    have hspec : Spec.map g (closedPoint F) ⤳ b := by
      apply ((𝒴.sch.left.fromSpecStalk _).isEmbedding.isInducing.specializes_iff).mp
      exact (congrArg (· ⤳ 𝒴.sch.left.fromSpecStalk _ b) hpt).mpr (genericPoint_specializes _)
    have hle := (PrimeSpectrum.asIdeal_le_asIdeal _ _).mpr
      ((PrimeSpectrum.le_iff_specializes _ _).mpr hspec)
    have hg : Function.Injective g.hom := (injective_iff_map_eq_zero _).mpr fun x hx ↦ by
      have hx' : x ∈ PrimeSpectrum.asIdeal (Spec.map g (closedPoint F)) :=
        show g.hom x ∈ (closedPoint F).asIdeal from hx ▸ zero_mem _
      simpa [b] using hle hx'
    exact fun a a' haa' ↦ hg (congrArg (algebraMap v F) haa')
  -- so the stalk maps of `ψ` and `p` at the closed point are isomorphisms
  have : Mono (ψ.stalkMap (closedPoint v)) := ConcreteCategory.mono_of_injective _
    fun a a' haa' ↦ hb (congrArg (stalkClosedPointIso (.of v)).hom.hom haa')
  have : IsSplitEpi (ψ.stalkMap (closedPoint v)) := IsSplitEpi.mk'
    ⟨inv (p.left.stalkMap (ψ (closedPoint v)) ≫ ψ.stalkMap (closedPoint v)) ≫
      p.left.stalkMap (ψ (closedPoint v)), by simp only [Category.assoc, IsIso.inv_hom_id]⟩
  have hψiso : IsIso (ψ.stalkMap (closedPoint v)) := isIso_of_mono_of_isSplitEpi _
  have : IsIso (p.left.stalkMap (ψ (closedPoint v))) :=
    IsIso.of_isIso_comp_right _ (ψ.stalkMap (closedPoint v))
  -- `ζ = ψ(𝔪_v)` is a component point: `p` is injective on its generizations
  have hw (z : 𝒴.sch.left) : 𝒳.sch.hom (p.left z) = 𝒴.sch.hom z :=
    congrArg (fun f ↦ f z) (Over.w p)
  refine ⟨ψ (closedPoint v), ⟨(hw _).symm.trans hξ'.1, fun x hx hxζ ↦ ?_⟩, ψ, hψ₁, rfl, hψiso⟩
  have hpx : p.left x = p.left (ψ (closedPoint v)) :=
    hξ'.2 (p.left x) ((hw x).trans hx) (hxζ.map p.left.continuous)
  have hinj : Function.Injective
      (Spec.map (p.left.stalkMap (ψ (closedPoint v))) ≫ 𝒳.sch.left.fromSpecStalk _) :=
    (Spec.map (p.left.stalkMap _) ≫ 𝒳.sch.left.fromSpecStalk _).isEmbedding.injective
  rw [Scheme.SpecMap_stalkMap_fromSpecStalk p.left (x := ψ (closedPoint v))] at hinj
  obtain ⟨q, rfl⟩ := Scheme.range_fromSpecStalk.ge hxζ
  obtain rfl : q = closedPoint _ :=
    hinj (hpx.trans (congrArg (fun z ↦ p.left z) Scheme.fromSpecStalk_closedPoint.symm))
  exact Scheme.fromSpecStalk_closedPoint

end NormalModel

end SectionConjecture.SmoothProjCurve
