import SectionConjecture.Foundations.CurveNormalModel
import SectionConjecture.Standard.ClosedCentreResidueField
import SectionConjecture.Standard.NodeCompletion
import SectionConjecture.Standard.NormalModelComponents
import SectionConjecture.Standard.RationalSubfieldGenus

/-!
# Valuations of positive genus are components of every semistable model

Let `𝒳` be a semistable model over a discrete valuation ring `O` of a curve with function field `F`,
and `v` a valuation ring of `F` over `O` whose residue field is a function field of nonzero genus
over the residue field `k` of `O`, assumed perfect. Then `v` is the valuation of a component of the
special fibre of `𝒳` (`NormalModel.exists_isComponentValuation_of_genus_ne_zero`).

Otherwise the centre of `v` on `𝒳` is a closed point. By `ClosedCentre.exists_mem_closure_of_chart`
the residue field of `v` embeds in a rational function field over an algebraic extension of `k`, so
its genus is `0` by Lüroth's theorem (`Standard.genus_eq_zero_of_mem_closure`).

In particular, a model whose components all have positive genus is determined by the curve: this is
the part of the uniqueness of the stable model (P. Deligne, D. Mumford, *The irreducibility of the
space of curves of given genus*, Publ. Math. IHÉS 36 (1969), Lemma 1.12) that concerns components of
positive genus.
-/

noncomputable section

namespace SectionConjecture.SmoothProjCurve

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing Polynomial

variable {K : Type} [Field K] {O : ValuationSubring K} {X : SmoothProjCurve K}
  {F : Type} [Field F] [Algebra K F]

/-- Every valuation ring over `O` has a centre on a normal model, by the valuative criterion. -/
theorem NormalModel.exists_centre (𝒳 : X.NormalModel O) (η : SAV.spec K F ⟶ X.toOver)
    {v : ValuationSubring F} (hv : v.comap (algebraMap K F) = O) :
    ∃ l : Spec (.of v) ⟶ 𝒳.sch.left,
      Spec.map (CommRingCat.ofHom (algebraMap v F)) ≫ l = 𝒳.genericPoint η := by
  have hsq : 𝒳.genericPoint η ≫ 𝒳.sch.hom = Spec.map (CommRingCat.ofHom (algebraMap v F)) ≫
      Spec.map (CommRingCat.ofHom (FundamentalInequality.toMap hv)) := by
    rw [𝒳.genericPoint_comp_hom, ← Spec.map_comp]
    rfl
  have hex : ValuativeCriterion.Existence 𝒳.sch.hom :=
    (UniversallyClosed.eq_valuativeCriterion ▸ (inferInstance : UniversallyClosed 𝒳.sch.hom)).1
  obtain ⟨⟨l, hl, -⟩⟩ := (hex
    { R := v
      K := F
      i₁ := 𝒳.genericPoint η
      i₂ := Spec.map (CommRingCat.ofHom (FundamentalInequality.toMap hv))
      commSq := ⟨hsq⟩ }).exists_lift
  exact ⟨l, hl⟩

/-- A field of finite type over `O`, in which the maximal ideal of `O` vanishes, is algebraic over
the residue field of `O`. -/
private theorem isAlgebraic_of_isMaximal {v : ValuationSubring F}
    (hv : v.comap (algebraMap K F) = O) {S : Type} [CommRing S] [Algebra O S]
    [Algebra.FiniteType O S] (a : S →+* v)
    (ha : a.comp (algebraMap O S) = FundamentalInequality.toMap hv)
    (hmax : ((maximalIdeal v).comap a).IsMaximal) (b : S) :
    letI := FundamentalInequality.residueAlgebra hv
    IsAlgebraic (ResidueField O) (residue v (a b)) := by
  let := FundamentalInequality.residueAlgebra hv
  let 𝔭 := (maximalIdeal v).comap a
  let : Field (S ⧸ 𝔭) := Ideal.Quotient.field 𝔭
  let i : S ⧸ 𝔭 →+* ResidueField v := Ideal.Quotient.lift 𝔭 ((residue v).comp a)
    fun x hx => (residue_eq_zero_iff _).mpr hx
  have hi (o : O) : i (algebraMap O (S ⧸ 𝔭) o) =
      algebraMap (ResidueField O) (ResidueField v) (residue O o) := by
    rw [FundamentalInequality.residueAlgebra_algebraMap_residue hv, ← ha]
    rfl
  have hloc : IsLocalHom (algebraMap O (S ⧸ 𝔭)) := ⟨fun o ho => by
    by_contra ho'
    have h1 := hi o
    rw [(residue_eq_zero_iff o).mpr ho', map_zero, map_eq_zero] at h1
    exact ho.ne_zero h1⟩
  let : Algebra (ResidueField O) (S ⧸ 𝔭) :=
    (ResidueField.lift (algebraMap O (S ⧸ 𝔭))).toAlgebra
  have : IsScalarTower O (ResidueField O) (S ⧸ 𝔭) := .of_algebraMap_eq fun _ => rfl
  have h1 : Algebra.FiniteType O (S ⧸ 𝔭) :=
    .of_surjective (Ideal.Quotient.mkₐ O 𝔭) Ideal.Quotient.mk_surjective
  have h2 : Algebra.FiniteType (ResidueField O) (S ⧸ 𝔭) :=
    .of_restrictScalars_finiteType O (ResidueField O) (S ⧸ 𝔭)
  have h3 : Module.Finite (ResidueField O) (S ⧸ 𝔭) :=
    finite_of_finite_type_of_isJacobsonRing _ _
  let i' : S ⧸ 𝔭 →ₐ[ResidueField O] ResidueField v := { i with
    commutes' := fun x => by
      obtain ⟨o, rfl⟩ := residue_surjective x
      exact hi o }
  exact (Algebra.IsAlgebraic.isAlgebraic (R := ResidueField O)
    (Ideal.Quotient.mk 𝔭 b)).algHom i'

/-- **The residue field of a valuation centred at a closed point of a semistable model.** The
hypothesis `h𝒳` is `NormalModel.IsSemistable`: the closed points of the geometric special fibres are
smooth points or ordinary double points. If `v` is centred at a closed point, finitely many elements
of its residue field, one of them transcendental over the residue field `k` of `O`, lie in `S(ζ)`
for a field `S` algebraic over `k` in an extension `Λ`. -/
theorem NormalModel.exists_mem_closure_of_isClosed [IsDiscreteValuationRing O]
    (𝒳 : X.NormalModel O)
    (h𝒳 : ∀ (κ : Type) [Field κ] [IsAlgClosed κ] (φ : O →+* κ), RingHom.ker φ = maximalIdeal O →
      ∀ x : (𝒳.fibre φ).X, IsClosed {x} →
        let R := (𝒳.fibre φ).X.presheaf.stalk x
        Nonempty (AdicCompletion (maximalIdeal R) R ≃+* PowerSeries κ) ∨
          Nonempty (AdicCompletion (maximalIdeal R) R ≃+* MvPowerSeries (Fin 2) κ ⧸
            Ideal.span {(MvPowerSeries.X 0 * MvPowerSeries.X 1 : MvPowerSeries (Fin 2) κ)}))
    (η : SAV.spec K F ⟶ X.toOver) (hη : Flat η.left ∧ Mono η.left) {v : ValuationSubring F}
    [IsDiscreteValuationRing v] (hv : v.comap (algebraMap K F) = O)
    (l : Spec (.of v) ⟶ 𝒳.sch.left)
    (hl : Spec.map (CommRingCat.ofHom (algebraMap v F)) ≫ l = 𝒳.genericPoint η)
    (hcl : IsClosed {l (closedPoint v)}) {T : Set (ResidueField v)} (hT : T.Finite)
    {h₀ : ResidueField v} (h₀T : h₀ ∈ T)
    (hh₀ : letI := FundamentalInequality.residueAlgebra hv; Transcendental (ResidueField O) h₀) :
    letI := FundamentalInequality.residueAlgebra hv
    ∃ (Λ : Type) (_ : Field Λ) (j : ResidueField v →+* Λ) (S : Subfield Λ) (ζ : Λ),
      (∀ x ∈ S, ∃ p : (ResidueField O)[X], p ≠ 0 ∧
        p.eval₂ (j.comp (algebraMap (ResidueField O) (ResidueField v))) x = 0) ∧
      ∀ t ∈ T, j t ∈ Subfield.closure (S ∪ {ζ}) := by
  obtain ⟨_, _⟩ := hη
  let Y := 𝒳.sch.left
  let y : Y := l (closedPoint v)
  -- an affine chart `Spec S` at the centre
  obtain ⟨U, hU, hyU, -⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top y)
  let S := Γ(Y, U)
  have : Nonempty U := ⟨⟨y, hyU⟩⟩
  obtain ⟨c, hc⟩ := Spec.map_surjective (hU.fromSpec ≫ 𝒳.sch.hom)
  let : Algebra O S := c.hom.toAlgebra
  have hft : Algebra.FiniteType O S := by
    have h : LocallyOfFiniteType (Spec.map c) := hc ▸ inferInstance
    exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp h
  let a : S ⟶ .of v := Y.presheaf.germ U y hyU ≫ Scheme.stalkClosedPointTo l
  have hal : Spec.map a ≫ hU.fromSpec = l := by
    have h1 : Spec.map (Y.presheaf.germ U y hyU) ≫ hU.fromSpec = Y.fromSpecStalk y :=
      hU.fromSpecStalk_eq_fromSpecStalk hyU
    rw [Spec.map_comp, Category.assoc, h1, Scheme.Spec_stalkClosedPointTo_fromSpecStalk]
  have ha : a.hom.comp (algebraMap O S) = FundamentalInequality.toMap hv := by
    have h : c ≫ a = CommRingCat.ofHom (FundamentalInequality.toMap hv) := by
      apply Spec.map_injective
      rw [Spec.map_comp, hc, ← 𝒳.comp_hom_eq η hv hl, ← Category.assoc, hal]
    exact congrArg CommRingCat.Hom.hom h
  -- `F` is the fraction field of `S`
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
  have hψa (s : S) : ψ.hom ((Y.presheaf.germ U _ hξU).hom s) = (a.hom s : F) := by
    have h : Y.presheaf.germ U _ hξU ≫ ψ = a ≫ CommRingCat.ofHom (algebraMap v F) := by
      apply Spec.map_injective
      rw [← cancel_mono hU.fromSpec]
      have h1 : Spec.map (Y.presheaf.germ U _ hξU) ≫ hU.fromSpec = Y.fromSpecStalk _ :=
        hU.fromSpecStalk_eq_fromSpecStalk hξU
      rw [Spec.map_comp, Category.assoc, h1, Scheme.Spec_stalkClosedPointTo_fromSpecStalk,
        Spec.map_comp, Category.assoc, hal, hl]
    exact congrArg (fun f => f.hom s) h
  have hfrac (x : F) : ∃ f g, a.hom g ≠ 0 ∧ x = (a.hom f : F) / a.hom g := by
    obtain ⟨z, rfl⟩ := hψ.2 x
    let : Algebra S (Y.presheaf.stalk (g (closedPoint F))) :=
      (Y.presheaf.germ U _ hξU).hom.toAlgebra
    have hloc : IsLocalization (hU.primeIdealOf ⟨_, hξU⟩).asIdeal.primeCompl
      (Y.presheaf.stalk (g (closedPoint F))) := hU.isLocalization_stalk ⟨_, hξU⟩
    obtain ⟨⟨s, t⟩, hst⟩ :=
      IsLocalization.surj (hU.primeIdealOf ⟨_, hξU⟩).asIdeal.primeCompl z
    have ht : ψ.hom ((Y.presheaf.germ U _ hξU).hom t) ≠ 0 :=
      ((IsLocalization.map_units (Y.presheaf.stalk (g (closedPoint F))) t).map ψ.hom).ne_zero
    rw [hψa] at ht
    refine ⟨s, t, fun h => ht (by rw [h]; rfl), ?_⟩
    rw [eq_div_iff ht, ← hψa, ← hψa]
    exact (map_mul ψ.hom _ _).symm.trans (congrArg ψ.hom hst)
  -- the centre is a closed point of the chart
  have hmax : ((maximalIdeal v).comap a.hom).IsMaximal := by
    have h1 : hU.fromSpec (Spec.map a (closedPoint v)) = y :=
      congrArg (fun f => f (closedPoint v)) hal
    have h2 : IsClosed {Spec.map a (closedPoint v)} := by
      have := hcl.preimage hU.fromSpec.continuous
      convert this
      ext z
      constructor
      · rintro rfl
        exact h1
      · intro hz
        exact hU.fromSpec.isOpenEmbedding.injective (hz.trans h1.symm)
    exact (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mp h2
  refine ClosedCentre.exists_mem_closure_of_chart hv a.hom ha hfrac
    (isAlgebraic_of_isMaximal hv a.hom ha hmax) (fun κ _ _ _ hκ 𝔫 h𝔫 hrat N => ?_) hT h₀T hh₀
  have hι : hU.fromSpec ≫ 𝒳.sch.hom = Spec.map (CommRingCat.ofHom (algebraMap O S)) := hc.symm
  obtain ⟨x, hx, ⟨e⟩⟩ :=
    NodeCompletion.exists_stalk_ringEquiv (κ := κ) 𝒳.sch.hom hU.fromSpec hι 𝔫 hrat
  exact NodeCompletion.exists_generators_of_completion 𝔫 e (h𝒳 κ (algebraMap O κ) hκ x hx) N

/-- **Valuations of positive genus are components of every semistable model.** Let `𝒳` be a
semistable model over `O` (the hypothesis `h𝒳` is `NormalModel.IsSemistable`) and `v` a valuation
ring of the function field over `O`. Suppose that the residue field of `v`, with the residue field
of `O` as constants, is isomorphic to a function field `L` over a perfect field `k`, of nonzero
genus over its field of constants. Then `v` is the valuation of a component of `𝒳`.

Proof. If the centre of `v` is not the generic point of a component, it is a closed point
(`isComponentPoint_iff_not_isClosed`). By `exists_mem_closure_of_isClosed` the residue field of `v`
embeds in a rational function field over an algebraic extension of the constants, so its genus is
`0` (`Standard.genus_eq_zero_of_mem_closure`). -/
theorem NormalModel.exists_isComponentValuation_of_genus_ne_zero [IsDiscreteValuationRing O]
    (𝒳 : X.NormalModel O)
    (h𝒳 : ∀ (κ : Type) [Field κ] [IsAlgClosed κ] (φ : O →+* κ), RingHom.ker φ = maximalIdeal O →
      ∀ x : (𝒳.fibre φ).X, IsClosed {x} →
        let R := (𝒳.fibre φ).X.presheaf.stalk x
        Nonempty (AdicCompletion (maximalIdeal R) R ≃+* PowerSeries κ) ∨
          Nonempty (AdicCompletion (maximalIdeal R) R ≃+* MvPowerSeries (Fin 2) κ ⧸
            Ideal.span {(MvPowerSeries.X 0 * MvPowerSeries.X 1 : MvPowerSeries (Fin 2) κ)}))
    (η : SAV.spec K F ⟶ X.toOver) (hη : Flat η.left ∧ Mono η.left) {v : ValuationSubring F}
    (hv : v.comap (algebraMap K F) = O) {k L : Type} [Field k] [PerfectField k] [Field L]
    [Algebra k L] (hL : TauCeti.IsFunctionField k L)
    (hg : TauCeti.genus (algebraicClosure k L) L ≠ 0) (σ : ResidueField O ≃+* k)
    (e : L ≃+* ResidueField v)
    (he : letI := FundamentalInequality.residueAlgebra hv
      ∀ c, e (algebraMap k L (σ c)) = algebraMap (ResidueField O) (ResidueField v) c) :
    ∃ ξ, 𝒳.IsComponentValuation η v ξ := by
  let := FundamentalInequality.residueAlgebra hv
  obtain ⟨h₀, hh₀⟩ := hL.exists_transcendental
  have : Algebra.EssFiniteType k L := hL.essFiniteType
  obtain ⟨T, hT⟩ := IntermediateField.fg_top_iff.mpr this
  -- the image of `h₀` is transcendental
  have hh₀' : Transcendental (ResidueField O) (e h₀) := by
    rintro ⟨p, hp, hp0⟩
    refine hh₀ ⟨p.map (σ : ResidueField O →+* k),
      (Polynomial.map_ne_zero_iff σ.injective).mpr hp, e.injective ?_⟩
    rw [map_zero, ← hp0, aeval_def, aeval_def, eval₂_map]
    change (e : L →+* ResidueField v) _ = _
    rw [hom_eval₂]
    congr 1
    exact RingHom.ext he
  -- `v` is a discrete valuation ring
  have hdvr : IsDiscreteValuationRing v := by
    obtain ⟨f, hf⟩ := residue_surjective (e h₀)
    let : Algebra O F := ((algebraMap K F).comp (algebraMap O K)).toAlgebra
    have : IsScalarTower O K F := .of_algebraMap_eq' rfl
    have hF := X.isFunctionField_of_flat_mono η hη
    have hf' : Transcendental (ResidueField O) (residue v ⟨f, f.2⟩) := by
      rw [Subtype.coe_eta, hf]
      exact hh₀'
    have := hF.finiteDimensional_adjoin
      (GaussValuation.transcendental_of_transcendental_residue hv f.2 hf')
    exact GaussValuation.isDiscreteValuationRing_of_transcendental_residue hv f.2 hf'
  obtain ⟨l, hl⟩ := 𝒳.exists_centre η hv
  have hy : 𝒳.sch.hom.base (l (closedPoint v)) = closedPoint O := by
    have := FundamentalInequality.isLocalHom_toMap hv
    have h := congrArg (fun f => f.base (closedPoint v)) (𝒳.comp_hom_eq η hv hl)
    exact h.trans (IsLocalRing.comap_closedPoint (FundamentalInequality.toMap hv))
  by_cases hcomp : 𝒳.IsComponentPoint (l (closedPoint v))
  · obtain ⟨w, -, hw⟩ := 𝒳.exists_isComponentValuation η hη _ hcomp
    have hvw : v = w := hw.eq_of_center 𝒳 l hl rfl
    refine ⟨l (closedPoint v), ?_⟩
    generalize l (closedPoint v) = ξ at hw
    exact hvw ▸ hw
  have hcl : IsClosed {l (closedPoint v)} := by
    rwa [𝒳.isComponentPoint_iff_not_isClosed _ hy, not_not] at hcomp
  obtain ⟨Λ, _, j, S, ζ, hS, hTζ⟩ := 𝒳.exists_mem_closure_of_isClosed h𝒳 η hη hv l hl hcl
    (T := e '' (insert h₀ (T : Set L))) ((T.finite_toSet.insert h₀).image e)
    ⟨h₀, Set.mem_insert _ _, rfl⟩ hh₀'
  refine absurd ?_ hg
  let : Algebra L Λ := (j.comp (e : L →+* ResidueField v)).toAlgebra
  let : Algebra k Λ := ((algebraMap L Λ).comp (algebraMap k L)).toAlgebra
  have : IsScalarTower k L Λ := .of_algebraMap_eq' rfl
  refine Standard.genus_eq_zero_of_mem_closure (Λ := Λ) hL S (fun x hx => ?_) ζ T.finite_toSet hT
    fun t ht => hTζ _ ⟨t, Set.mem_insert_of_mem _ ht, rfl⟩
  obtain ⟨p, hp, hpx⟩ := hS x hx
  refine ⟨p.map (σ : ResidueField O →+* k), (Polynomial.map_ne_zero_iff σ.injective).mpr hp, ?_⟩
  rw [aeval_def, eval₂_map, ← hpx]
  congr 1
  exact RingHom.ext fun c => congrArg j (he c)

end SectionConjecture.SmoothProjCurve
