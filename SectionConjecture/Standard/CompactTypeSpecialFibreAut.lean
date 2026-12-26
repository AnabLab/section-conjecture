import SectionConjecture.AbelianVarieties.GoodModelBaseChange
import SectionConjecture.Standard.CurveNormalModelUniqueness
import SectionConjecture.Standard.HenselianExtension
import SectionConjecture.Standard.ReducedCurve
import SectionConjecture.Standard.RelativePicChart

/-!
# Automorphisms of a normal model and the special fibre (S6 of step 5 of #2313)

Inputs for `SmoothProjCurve.NormalModel.exists_specialFibre_aut` (`CompactTypeAction.lean`): the
special fibre of an automorphism of a normal model fixes the normalization of a component whose
valuation it fixes and on whose residue field it acts trivially.

* `ValuationSubring.eq_of_comap_eq_of_henselian`: a henselian valuation ring has only one extension
  to an algebraic extension of its field.
* `NormalModel.genericPoint_comp_aut`: an extension `T` of an automorphism `τ` of the curve acts on
  the generic point of the model by `τ_F`.
* `NormalModel.fromSpecResidueField_comp_aut`: if `τ_F` fixes the valuation `u` of the component
  of `ζ` and acts trivially on `κ(u)`, then `T` is the identity on `Spec κ(ζ)`.
* `NormalModel.isComponentValuation_of_isPullback`: let `𝒴 = 𝒳 ⊗_O O'`, `ζ'` a component point of
  `𝒴` that is the only point of the special fibre over `ζ`, and `u` a valuation over the
  valuation `v` of `ζ`. Then `u` is the valuation of `ζ'`.
* `NormalModel.exists_fibre_aut`: the statement for a model `𝒴` with a cartesian square to `𝒳`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing
open OAI.NumberTheory.Transcendence

namespace SectionConjecture

/-- **A henselian valuation ring has at most one extension** to an algebraic extension of its
field: both extensions are the integral closure. -/
theorem ValuationSubring.eq_of_comap_eq_of_henselian {K L : Type*} [Field K] [Field L]
    [Algebra K L] [Algebra.IsAlgebraic K L] {V : ValuationSubring K} [HenselianLocalRing V]
    {W W' : ValuationSubring L} (h : W.comap (algebraMap K L) = V)
    (h' : W'.comap (algebraMap K L) = V) : W = W' := by
  ext x
  exact ⟨fun hx => FundamentalInequality.mem_of_isIntegral h'
      (Standard.isIntegral_of_mem_of_henselian h hx),
    fun hx => FundamentalInequality.mem_of_isIntegral h
      (Standard.isIntegral_of_mem_of_henselian h' hx)⟩

namespace SmoothProjCurve

/-! ### The generic fibre of a base change -/

private theorem pullbackComp_hom_fst_fst {T U S : Scheme} (f : T ⟶ U) (g : U ⟶ S) (Y : Over S) :
    ((Over.pullbackComp f g).hom.app Y).left ≫
        pullback.fst (pullback.snd Y.hom g) f ≫ pullback.fst Y.hom g =
      pullback.fst Y.hom (f ≫ g) := by
  have h := conjugateEquiv_counit (Over.mapPullbackAdj (f ≫ g))
    ((Over.mapPullbackAdj f).comp (Over.mapPullbackAdj g)) (Over.mapComp f g).inv Y
  rw [Adjunction.comp_counit_app] at h
  have hl := congrArg CommaMorphism.left h
  change ((Over.pullbackComp f g).hom.app Y).left ≫
      (pullback.fst (pullback.snd Y.hom g) f ≫ pullback.fst Y.hom g) =
    𝟙 _ ≫ pullback.fst Y.hom (f ≫ g) at hl
  simpa only [Category.id_comp] using hl

private theorem pullbackComp_inv_fst {T U S : Scheme} (f : T ⟶ U) (g : U ⟶ S) (Y : Over S) :
    ((Over.pullbackComp f g).inv.app Y).left ≫ pullback.fst Y.hom (f ≫ g) =
      pullback.fst (pullback.snd Y.hom g) f ≫ pullback.fst Y.hom g := by
  rw [← pullbackComp_hom_fst_fst f g Y, ← Category.assoc, ← Over.comp_left]
  simp

private theorem eqToHom_fst {T S : Scheme} {f g : T ⟶ S} (h : f = g) (Y : Over S) :
    (eqToHom (GoodModel.pullback_obj_congr h Y)).left ≫ pullback.fst Y.hom g =
      pullback.fst Y.hom f := by
  subst h
  exact Category.id_comp _

/-- The pasting of the pullbacks of `Y` along the two sides of a square of schemes, followed by the
base change of an isomorphism `e`, is compatible with the projections to `Y`. -/
private theorem pasting_inv_fst {R T U S : Scheme} (genF : R ⟶ T) (intF : T ⟶ S) (baseF : R ⟶ U)
    (baseO : U ⟶ S) (h : genF ≫ intF = baseF ≫ baseO) (Y : Over S) {Z : Over U}
    (e : (Over.pullback baseO).obj Y ≅ Z) :
    ((((Over.pullbackComp genF intF).app Y).symm ≪≫ eqToIso (GoodModel.pullback_obj_congr h Y) ≪≫
        (Over.pullbackComp baseF baseO).app Y) ≪≫ (Over.pullback baseF).mapIso e).inv.left ≫
      pullback.fst (pullback.snd Y.hom intF) genF ≫ pullback.fst Y.hom intF =
      pullback.fst Z.hom baseF ≫ e.inv.left ≫ pullback.fst Y.hom baseO := by
  have h1 : ((Over.pullback baseF).map e.inv).left ≫
      pullback.fst (pullback.snd Y.hom baseO) baseF = pullback.fst Z.hom baseF ≫ e.inv.left :=
    pullback.lift_fst _ _ _
  have h2 := pullbackComp_inv_fst baseF baseO Y
  have h3 : (eqToHom (GoodModel.pullback_obj_congr h Y).symm).left ≫
      pullback.fst Y.hom (genF ≫ intF) = pullback.fst Y.hom (baseF ≫ baseO) :=
    eqToHom_fst h.symm Y
  have h4 := pullbackComp_hom_fst_fst genF intF Y
  change (((Over.pullback baseF).map e.inv).left ≫
    (((Over.pullbackComp baseF baseO).inv.app Y).left ≫
      (eqToHom (GoodModel.pullback_obj_congr h Y).symm).left) ≫
        ((Over.pullbackComp genF intF).hom.app Y).left) ≫
      pullback.fst (pullback.snd Y.hom intF) genF ≫ pullback.fst Y.hom intF = _
  simp only [Category.assoc]
  rw [h4, h3, h2, ← Category.assoc, h1, Category.assoc]

/-- The generic fibre of `V ×_O W` maps to that of `V`, through `genericFibreBaseChangeIso` and the
base change of an isomorphism `e`, compatibly with the projections to `V`. -/
theorem genericFibreBaseChangeIso_inv_fst {k Ω : Type} [Field k] [Field Ω]
    {O : ValuationSubring k} (φ : k →+* Ω) {W : ValuationSubring Ω} (hW : W.comap φ = O)
    (V : Over (Spec (.of O))) {E : Over (Spec (.of k))} (e : (genericFibre O).obj V ≅ E) :
    (GoodModel.genericFibreBaseChangeIso φ hW V ≪≫
        (Over.pullback (Spec.map (CommRingCat.ofHom φ))).mapIso e).inv.left ≫
      pullback.fst (pullback.snd V.hom
        (Spec.map (CommRingCat.ofHom (GoodModel.comapRingHom φ hW))))
          (Spec.map (CommRingCat.ofHom (algebraMap W Ω))) ≫ pullback.fst V.hom _ =
      pullback.fst E.hom (Spec.map (CommRingCat.ofHom φ)) ≫ e.inv.left ≫
        pullback.fst V.hom (Spec.map (CommRingCat.ofHom (algebraMap O k))) :=
  pasting_inv_fst _ _ _ _ (GoodModel.spec_map_comp_comapRingHom φ hW) V e

namespace NormalModel

variable {K : Type} [Field K] {O : ValuationSubring K} {X : SmoothProjCurve K}
  {F : Type} [Field F] [Algebra K F]

/-! ### Automorphisms and residue fields -/

private theorem isDominant_spec_fraction (v : ValuationSubring F) :
    IsDominant (Spec.map (CommRingCat.ofHom (algebraMap v F))) :=
  ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical (algebraMap v F)).mpr
    (((RingHom.injective_iff_ker_eq_bot (algebraMap v F)).mp Subtype.val_injective).trans_le
      bot_le)⟩

/-- An automorphism `T` of `𝒳` that extends `τ` acts on the generic point `Spec F → 𝒳` by `τ_F`. -/
theorem genericPoint_comp_aut (𝒳 : X.NormalModel O) (η : SAV.spec K F ⟶ X.toOver)
    (τ : Aut X.toOver) (τF : F ≃ₐ[K] F) (hτ : η ≫ τ.hom = SAV.specMap τF.toAlgHom ≫ η)
    (T : Aut 𝒳.sch)
    (hT : (genericFibre O).map T.hom ≫ 𝒳.generic.hom = 𝒳.generic.hom ≫ τ.hom) :
    𝒳.genericPoint η ≫ T.hom.left =
      Spec.map (CommRingCat.ofHom (τF : F →+* F)) ≫ 𝒳.genericPoint η := by
  have h1 : 𝒳.generic.inv ≫ (genericFibre O).map T.hom = τ.hom ≫ 𝒳.generic.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← hT, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have h2 : ((genericFibre O).map T.hom).left ≫ pullback.fst 𝒳.sch.hom
      (Spec.map (CommRingCat.ofHom (algebraMap O K))) =
        pullback.fst 𝒳.sch.hom _ ≫ T.hom.left := pullback.lift_fst _ _ _
  have h1' : 𝒳.generic.inv.left ≫ ((genericFibre O).map T.hom).left =
      τ.hom.left ≫ 𝒳.generic.inv.left := congrArg CommaMorphism.left h1
  have h3 : η.left ≫ τ.hom.left = Spec.map (CommRingCat.ofHom (τF : F →+* F)) ≫ η.left :=
    congrArg CommaMorphism.left hτ
  simp only [genericPoint, Category.assoc]
  rw [← h2, reassoc_of% h1', reassoc_of% h3]

/-- **`T` is the identity on the residue field of a component** whose valuation `u` is fixed by
`τ_F`, if `τ_F` acts trivially on `κ(u)`. -/
theorem fromSpecResidueField_comp_aut (𝒳 : X.NormalModel O) (η : SAV.spec K F ⟶ X.toOver)
    (τF : F ≃ₐ[K] F) (T : Aut 𝒳.sch)
    (hT : 𝒳.genericPoint η ≫ T.hom.left =
      Spec.map (CommRingCat.ofHom (τF : F →+* F)) ≫ 𝒳.genericPoint η)
    {u : ValuationSubring F} (hu : u.comap (algebraMap K F) = O) {ζ : 𝒳.sch.left}
    (h : 𝒳.IsComponentValuation η u ζ) (hfix : ∀ x, τF x ∈ u ↔ x ∈ u)
    (htriv : ∀ x ∈ u, u.valuation (τF x - x) < 1) :
    𝒳.sch.left.fromSpecResidueField ζ ≫ T.hom.left = 𝒳.sch.left.fromSpecResidueField ζ := by
  obtain ⟨-, φ, hφ, rfl, -⟩ := h
  let t : u →+* u := ((τF : F →+* F).comp u.subtype).codRestrict u.toSubring
    fun x => (hfix x).mpr x.2
  -- `T` acts on `Spec u → 𝒳` by the restriction `t` of `τ_F` to `u`
  have h1 : φ ≫ T.hom.left = Spec.map (CommRingCat.ofHom t) ≫ φ := by
    have := isDominant_spec_fraction u
    refine ext_of_isDominant_of_isSeparated 𝒳.sch.hom ?_
      (Spec.map (CommRingCat.ofHom (algebraMap u F))) ?_
    · rw [Category.assoc, Over.w T.hom, Category.assoc, 𝒳.comp_hom_eq η hu hφ, ← Spec.map_comp]
      congr 1
      ext x
      exact (τF.commutes _).symm
    · have e : Spec.map (CommRingCat.ofHom (algebraMap u F)) ≫ Spec.map (CommRingCat.ofHom t) =
          Spec.map (CommRingCat.ofHom (τF : F →+* F)) ≫
            Spec.map (CommRingCat.ofHom (algebraMap u F)) := by
        rw [← Spec.map_comp, ← Spec.map_comp]
        rfl
      rw [reassoc_of% hφ, hT, reassoc_of% e, hφ]
  -- `t` induces the identity on `κ(u)`
  have h2 : Spec.map (CommRingCat.ofHom (residue u)) ≫ Spec.map (CommRingCat.ofHom t) =
      Spec.map (CommRingCat.ofHom (residue u)) := by
    rw [← Spec.map_comp]
    congr 1
    ext x
    change residue u (t x) = residue u x
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
    exact (ValuationSubring.valuation_lt_one_iff u _).mpr (htriv x x.2)
  let r := Spec.map (CommRingCat.ofHom (residue u)) ≫ φ
  have h3 : r ≫ T.hom.left = r := by
    simp only [r, Category.assoc]
    rw [h1, reassoc_of% h2]
  -- `Spec κ(u) → 𝒳` factors through `Spec κ(ζ)` by an epimorphism
  have key : ∀ (q : Spec (.of (ResidueField u))) (z : 𝒳.sch.left), r q = z →
      𝒳.sch.left.fromSpecResidueField z ≫ T.hom.left = 𝒳.sch.left.fromSpecResidueField z := by
    rintro q z rfl
    let s := r.residueFieldMap q
    have : Flat (Spec.map s) := Flat.SpecMap_iff.mpr <| by
      let := s.hom.toAlgebra
      exact RingHom.flat_algebraMap_iff.mpr inferInstance
    have : Surjective (Spec.map s) :=
      ⟨fun y => ⟨closedPoint _, Subsingleton.elim (α := PrimeSpectrum _) _ _⟩⟩
    have : Epi (Spec.map s) := Flat.epi_of_flat_of_surjective _
    rw [← cancel_epi (Spec.map s), ← Category.assoc,
      Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField, Category.assoc, h3]
  exact key (closedPoint _) _ (congrArg φ.base (comap_closedPoint (residue u)))

/-! ### The components of a base change -/

variable {L : Type} [Field L] [Algebra K L] {O' : ValuationSubring L} {Y : SmoothProjCurve L}
  {FL : Type} [Field FL] [Algebra L FL] [Algebra F FL]

/-- **The valuations of the components of `𝒴 = 𝒳 ⊗_O O'`.** Let `ζ'` be a component point of `𝒴`
that is the only point of its special fibre over `ζ`, `v` the valuation of `ζ` and `u` a valuation
of `F_L` over `v` and over `O'`. Then `u` is the valuation of `ζ'`: the maps `Spec u → Spec v → 𝒳`
and `Spec u → Spec O'` give `Spec u → 𝒴`, and `𝒪_{𝒴,ζ'}`, which is a valuation ring, is dominated
by `u`. -/
theorem isComponentValuation_of_isPullback [IsDiscreteValuationRing O']
    (𝒳 : X.NormalModel O) (𝒴 : Y.NormalModel O') (ηX : SAV.spec K F ⟶ X.toOver)
    (ηL : SAV.spec L FL ⟶ Y.toOver) (hηL : Flat ηL.left ∧ Mono ηL.left)
    {hO' : O'.comap (algebraMap K L) = O} {p : 𝒴.sch.left ⟶ 𝒳.sch.left}
    (hp : IsPullback p 𝒴.sch.hom 𝒳.sch.hom
      (Spec.map (CommRingCat.ofHom (FundamentalInequality.toMap hO'))))
    (hgen : 𝒴.genericPoint ηL ≫ p =
      Spec.map (CommRingCat.ofHom (algebraMap F FL)) ≫ 𝒳.genericPoint ηX)
    (halg : (algebraMap F FL).comp (algebraMap K F) = (algebraMap L FL).comp (algebraMap K L))
    {v : ValuationSubring F} (hv : v.comap (algebraMap K F) = O) {ζ : 𝒳.sch.left}
    (h : 𝒳.IsComponentValuation ηX v ζ) {u : ValuationSubring FL}
    (huv : u.comap (algebraMap F FL) = v) (huO : u.comap (algebraMap L FL) = O')
    {ζ' : 𝒴.sch.left} (hζ' : 𝒴.IsComponentPoint ζ')
    (huniq : ∀ z, 𝒴.sch.hom.base z = closedPoint O' → p.base z = ζ → z = ζ') :
    𝒴.IsComponentValuation ηL u ζ' := by
  obtain ⟨-, φ, hφ, rfl, -⟩ := h
  have hw : (Spec.map (CommRingCat.ofHom (FundamentalInequality.toMap huv)) ≫ φ) ≫ 𝒳.sch.hom =
      Spec.map (CommRingCat.ofHom (FundamentalInequality.toMap huO)) ≫
        Spec.map (CommRingCat.ofHom (FundamentalInequality.toMap hO')) := by
    rw [Category.assoc, 𝒳.comp_hom_eq ηX hv hφ, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext x
    exact congr($halg (x : K))
  let l := hp.lift _ _ hw
  have hl1 : l ≫ p = Spec.map (CommRingCat.ofHom (FundamentalInequality.toMap huv)) ≫ φ :=
    hp.lift_fst _ _ hw
  have hl2 : l ≫ 𝒴.sch.hom = Spec.map (CommRingCat.ofHom (FundamentalInequality.toMap huO)) :=
    hp.lift_snd _ _ hw
  have hl : Spec.map (CommRingCat.ofHom (algebraMap u FL)) ≫ l = 𝒴.genericPoint ηL := by
    refine hp.hom_ext ?_ ?_
    · rw [Category.assoc, hl1, hgen, ← hφ, ← Category.assoc, ← Category.assoc, ← Spec.map_comp,
        ← Spec.map_comp]
      rfl
    · rw [Category.assoc, hl2, 𝒴.genericPoint_comp_hom, ← Spec.map_comp]
      rfl
  have := FundamentalInequality.isLocalHom_toMap huv
  have := FundamentalInequality.isLocalHom_toMap huO
  have hc : l (closedPoint u) = ζ' := by
    refine huniq _ ?_ ?_
    · refine (congrArg (fun f => f (closedPoint u)) hl2).trans ?_
      exact comap_closedPoint (FundamentalInequality.toMap huO)
    · refine (congrArg (fun f => f (closedPoint u)) hl1).trans ?_
      exact congrArg φ.base (comap_closedPoint (FundamentalInequality.toMap huv))
  obtain ⟨u', -, hu'⟩ := 𝒴.exists_isComponentValuation ηL hηL ζ' hζ'
  exact hu'.eq_of_center 𝒴 l hl hc ▸ hu'

/-- **The special fibre of `T⁻¹` fixes the normalization of a component** (S6 of step 5 of #2313),
for a normal model `𝒴` over `O'` with a cartesian square to `𝒳` and `j : 𝒳_κ → 𝒴` the special
fibre, along `ρ' : O' → κ` over the residue map of `O`.

`ν` maps the generic point of `C` to the generic point `ζ'` of a component of `𝒴_κ`, whose valuation
is `u` (`isComponentValuation_of_isPullback`). `T` is the identity on `Spec κ(ζ')`
(`fromSpecResidueField_comp_aut`), so `ν ≫ j ≫ T⁻¹` and `ν ≫ j` agree at the generic point of the
integral curve `C`, hence agree, as `𝒴` is separated. -/
theorem exists_fibre_aut [IsDiscreteValuationRing O] [HenselianLocalRing O]
    [Algebra.IsAlgebraic K L] [IsDiscreteValuationRing O']
    (𝒳 : X.NormalModel O) (𝒴 : Y.NormalModel O') (ηX : SAV.spec K F ⟶ X.toOver)
    (hη : Flat ηX.left ∧ Mono ηX.left)
    (ηL : SAV.spec L FL ⟶ Y.toOver) (hηL : Flat ηL.left ∧ Mono ηL.left)
    {hO' : O'.comap (algebraMap K L) = O} {p : 𝒴.sch.left ⟶ 𝒳.sch.left}
    (hp : IsPullback p 𝒴.sch.hom 𝒳.sch.hom
      (Spec.map (CommRingCat.ofHom (FundamentalInequality.toMap hO'))))
    (hgen : 𝒴.genericPoint ηL ≫ p =
      Spec.map (CommRingCat.ofHom (algebraMap F FL)) ≫ 𝒳.genericPoint ηX)
    (ρ' : O' →+* ResidueField O)
    (hρ' : ρ'.comp (FundamentalInequality.toMap hO') = residue O)
    {j : (RelPic.specialFibre 𝒳.toSFT).X ⟶ 𝒴.sch.left}
    (hjp : j ≫ p = pullback.fst 𝒳.sch.hom (Spec.map (CommRingCat.ofHom (residue O))))
    (hjs : j ≫ 𝒴.sch.hom = pullback.snd 𝒳.sch.hom (Spec.map (CommRingCat.ofHom (residue O))) ≫
      Spec.map (CommRingCat.ofHom ρ'))
    (τF : FL ≃ₐ[L] FL) (T : Aut 𝒴.sch)
    (hT : 𝒴.genericPoint ηL ≫ T.hom.left =
      Spec.map (CommRingCat.ofHom (τF : FL →+* FL)) ≫ 𝒴.genericPoint ηL)
    {v : ValuationSubring F} {ζ : 𝒳.sch.left} (h : 𝒳.IsComponentValuation ηX v ζ)
    {C : SmoothProjCurve (ResidueField O)} (ν : C.toSFT ⟶ RelPic.specialFibre 𝒳.toSFT)
    (hν : ∃ y, (ν.hom ≫ pullback.fst _ _).base y = ζ)
    {u : ValuationSubring FL} (huv : u.comap (algebraMap F FL) = v)
    (hfix : ∀ x, τF x ∈ u ↔ x ∈ u) (htriv : ∀ x ∈ u, u.valuation (τF x - x) < 1) :
    ∃ α : RelPic.specialFibre 𝒳.toSFT ⟶ RelPic.specialFibre 𝒳.toSFT, IsIso α ∧ ν ≫ α = ν ∧
      α.hom ≫ j = j ≫ T.inv.left := by
  -- the square of the special fibre
  have hρs : Function.Surjective ρ' := fun x => by
    obtain ⟨y, rfl⟩ := residue_surjective x
    exact ⟨_, congr($hρ' y)⟩
  have hs : IsPullback j (pullback.snd 𝒳.sch.hom (Spec.map (CommRingCat.ofHom (residue O))))
      𝒴.sch.hom (Spec.map (CommRingCat.ofHom ρ')) := by
    refine IsPullback.of_right (h₁₂ := p) (v₁₃ := 𝒳.sch.hom)
      (h₂₂ := Spec.map (CommRingCat.ofHom (FundamentalInequality.toMap hO'))) ?_ hjs hp
    rw [hjp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hρ']
    exact IsPullback.of_hasPullback _ _
  have hTo : T.hom.left ≫ 𝒴.sch.hom = 𝒴.sch.hom := Over.w T.hom
  have hTi : T.inv.left ≫ 𝒴.sch.hom = 𝒴.sch.hom := Over.w T.inv
  have hoi : T.hom.left ≫ T.inv.left = 𝟙 _ := congrArg CommaMorphism.left T.hom_inv_id
  have hio : T.inv.left ≫ T.hom.left = 𝟙 _ := congrArg CommaMorphism.left T.inv_hom_id
  -- `α` and its inverse
  let sf := RelPic.specialFibre 𝒳.toSFT
  let α : sf ⟶ sf := ⟨hs.lift (j ≫ T.inv.left) sf.π (by rw [Category.assoc, hTi]; exact hjs),
    hs.lift_snd _ _ _⟩
  let β : sf ⟶ sf := ⟨hs.lift (j ≫ T.hom.left) sf.π (by rw [Category.assoc, hTo]; exact hjs),
    hs.lift_snd _ _ _⟩
  have hα : α.hom ≫ j = j ≫ T.inv.left := hs.lift_fst _ _ _
  have hβ : β.hom ≫ j = j ≫ T.hom.left := hs.lift_fst _ _ _
  have hαβ : α ≫ β = 𝟙 sf := SFT.Hom.ext <| hs.hom_ext
    (by rw [SFT.comp_hom, Category.assoc, hβ, reassoc_of% hα, hio]; simp)
    ((α ≫ β).over.trans (𝟙 sf : sf ⟶ sf).over.symm)
  have hβα : β ≫ α = 𝟙 sf := SFT.Hom.ext <| hs.hom_ext
    (by rw [SFT.comp_hom, Category.assoc, hα, reassoc_of% hβ, hoi]; simp)
    ((β ≫ α).over.trans (𝟙 sf : sf ⟶ sf).over.symm)
  refine ⟨α, ⟨β, hαβ, hβα⟩, ?_, hα⟩
  -- the point `ζ'`
  let i := pullback.fst 𝒳.sch.hom (Spec.map (CommRingCat.ofHom (residue O)))
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom (residue O))) :=
    IsClosedImmersion.spec_of_surjective _ residue_surjective
  have hi : IsClosedImmersion i := inferInstanceAs (IsClosedImmersion (pullback.fst _ _))
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom ρ')) :=
    IsClosedImmersion.spec_of_surjective _ hρs
  have hj : IsClosedImmersion j := MorphismProperty.of_isPullback hs.flip inferInstance
  have : IsLocalHom ρ' := .of_surjective ρ' hρs
  have hrange (z) (hz : 𝒴.sch.hom.base z = closedPoint O') : ∃ z', j.base z' = z := by
    obtain ⟨z', hz', -⟩ := Scheme.exists_preimage_of_isPullback hs z
      (closedPoint (ResidueField O)) (hz.trans (comap_closedPoint ρ').symm)
    exact ⟨z', hz'⟩
  have hj₀ (z) : 𝒴.sch.hom.base (j.base z) = closedPoint O' :=
    (congrArg (fun f => f.base z) hs.w).trans <|
      (congrArg _ (Subsingleton.elim (α := PrimeSpectrum _) _ (closedPoint (ResidueField O)))).trans
        (comap_closedPoint ρ')
  have hiw : i ≫ 𝒳.sch.hom = pullback.snd 𝒳.sch.hom (Spec.map (CommRingCat.ofHom (residue O))) ≫
      Spec.map (CommRingCat.ofHom (residue O)) := pullback.condition
  have hi₀ (z) : 𝒳.sch.hom.base (i.base z) = closedPoint O :=
    (congrArg (fun f => f.base z) hiw).trans <|
      (congrArg _ (Subsingleton.elim (α := PrimeSpectrum _) _ (closedPoint (ResidueField O)))).trans
        (comap_closedPoint (residue O))
  have hjpi (z) : p.base (j.base z) = i.base z := congrArg (fun f => f.base z) hjp
  have hinj : Function.Injective i.base := hi.isClosedEmbedding.injective
  have := C.geometricallyIntegral
  have : IsIntegral C.toOver.left :=
    GeometricallyIntegral.isIntegral_of_subsingleton C.toOver.hom
  have : IsIntegral C.toSFT.X := this
  let c := _root_.genericPoint C.toSFT.X
  have hcζ : i.base (ν.hom.base c) = ζ := by
    obtain ⟨y, hy⟩ := hν
    exact h.1.2 _ (hi₀ _) (hy ▸ (genericPoint_specializes y).map (ν.hom ≫ i).continuous)
  let ζ' := (ν.hom ≫ j).base c
  have hζ' : 𝒴.IsComponentPoint ζ' := by
    refine ⟨hj₀ _, fun x hx hxζ => ?_⟩
    obtain ⟨z, rfl⟩ := hrange x hx
    have hz : z ⤳ ν.hom.base c := hj.isClosedEmbedding.isInducing.specializes_iff.mp hxζ
    have := h.1.2 (i.base z) (hi₀ z) (hcζ ▸ hz.map i.continuous)
    exact congrArg j.base (hinj (this.trans hcζ.symm))
  -- the valuations
  have hv : v.comap (algebraMap K F) = O := by
    obtain ⟨v', hv', h'⟩ := 𝒳.exists_isComponentValuation ηX hη ζ h.1
    exact h'.eq 𝒳 h ▸ hv'
  have halg : (algebraMap F FL).comp (algebraMap K F) =
      (algebraMap L FL).comp (algebraMap K L) := by
    have e1 := 𝒴.genericPoint_comp_hom ηL
    have e2 := 𝒳.genericPoint_comp_hom ηX
    have e3 : 𝒴.genericPoint ηL ≫ p ≫ 𝒳.sch.hom = _ := congrArg (𝒴.genericPoint ηL ≫ ·) hp.w
    rw [reassoc_of% hgen, e2, reassoc_of% e1, ← Spec.map_comp, ← Spec.map_comp] at e3
    refine IsLocalization.ringHom_ext (nonZeroDivisors O) (S := K) ?_
    ext x
    exact congr(($(Spec.map_injective e3)).hom x)
  have huO : u.comap (algebraMap L FL) = O' := by
    refine ValuationSubring.eq_of_comap_eq_of_henselian (V := O) ?_ hO'
    rw [← hv, ← huv, ValuationSubring.comap_comap, ValuationSubring.comap_comap, halg]
  have hu : 𝒴.IsComponentValuation ηL u ζ' :=
    isComponentValuation_of_isPullback 𝒳 𝒴 ηX ηL hηL hp hgen halg hv h huv huO hζ'
      fun z hz hz' => by
      obtain ⟨z, rfl⟩ := hrange z hz
      exact congrArg j.base (hinj ((hjpi z).symm.trans hz' |>.trans hcζ.symm))
  have hres := 𝒴.fromSpecResidueField_comp_aut ηL τF T hT huO hu hfix htriv
  have hres' : 𝒴.sch.left.fromSpecResidueField ζ' ≫ T.inv.left =
      𝒴.sch.left.fromSpecResidueField ζ' := by
    conv_lhs => rw [← hres]
    rw [Category.assoc, hoi, Category.comp_id]
  -- the two maps `C → 𝒴` agree at the generic point
  have hdom : IsDominant (C.toSFT.X.fromSpecResidueField c) := by
    refine ⟨?_⟩
    rw [DenseRange, Scheme.range_fromSpecResidueField]
    exact dense_iff_closure_eq.mpr (genericPoint_closure _)
  have hmain : (ν.hom ≫ j) ≫ T.inv.left = ν.hom ≫ j := by
    refine ext_of_isDominant_of_isSeparated 𝒴.sch.hom (by rw [Category.assoc, hTi])
      (C.toSFT.X.fromSpecResidueField c) ?_
    rw [← Category.assoc, ← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField,
      Category.assoc, hres']
  have : Mono j := inferInstance
  refine SFT.Hom.ext ((cancel_mono j).mp ?_)
  rw [SFT.comp_hom, Category.assoc, hα, ← Category.assoc, hmain]

end NormalModel

end SmoothProjCurve

end SectionConjecture
