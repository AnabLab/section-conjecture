import SectionConjecture.Standard.CoverSpecialization.BaseRing
import SectionConjecture.Standard.CoverSpecialization.DiscreteDomination
import SectionConjecture.Standard.CoverSpecialization.Extension
import SectionConjecture.Standard.CoverSpecialization.TorsorDescent

/-!
# Extension of torsors over valuation rings which dominate a Noetherian domain

Let `D` be a Noetherian local domain, contained in and dominated by a valuation ring `V` of an
algebraically closed field `L`, and let `X` be smooth and proper over `D`. Torsors over `X_L` under
finite groups of order invertible in `D` extend to `X_V` (`extends_valuationSubring`).

Let `K` be the algebraic closure of `Frac D` in `L`. The torsor descends to `X_K`. It extends over a
valuation ring `W` of `K` which is a union of discrete valuation rings and has the same center as
`V` on the integral closure of `D`. The localization `B` of the integral closure at this center is
strictly henselian and `B → W` is local, so the torsor extends over `B`, and `B` maps to `V`.
-/

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace

namespace SectionConjecture.Standard.CoverSpecialization

-- Keep the original instance for `⟶` after the Stacks imports in HenselianProperCovers.
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver

open OAI.NumberTheory.Transcendence

section StageMap

variable {D B B' : Type} [CommRing D] [CommRing B] [CommRing B'] {X : Scheme.{0}}
  (f : X ⟶ Spec (.of D)) (β : D →+* B) (β' : D →+* B') (σ : B →+* B') (h : σ.comp β = β')

/-- The base change `X_{B'} ⟶ X_B` of a `D`-scheme `X`, for `D`-algebras `B` and `B'`. -/
noncomputable def stageMap : pullback f (Spec.map (CommRingCat.ofHom β')) ⟶
    pullback f (Spec.map (CommRingCat.ofHom β)) :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom σ)) (by
    rw [pullback.condition, Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h])

@[reassoc]
theorem stageMap_fst : stageMap f β β' σ h ≫ pullback.fst _ _ = pullback.fst _ _ :=
  pullback.lift_fst ..

@[reassoc]
theorem stageMap_snd : stageMap f β β' σ h ≫ pullback.snd _ _ =
    pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom σ) :=
  pullback.lift_snd ..

theorem eq_stageMap (m : pullback f (Spec.map (CommRingCat.ofHom β')) ⟶
    pullback f (Spec.map (CommRingCat.ofHom β))) (h₁ : m ≫ pullback.fst _ _ = pullback.fst _ _)
    (h₂ : m ≫ pullback.snd _ _ = pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom σ)) :
    m = stageMap f β β' σ h :=
  pullback.hom_ext (h₁.trans (stageMap_fst ..).symm) (h₂.trans (stageMap_snd ..).symm)

theorem isPullback_stageMap : IsPullback (stageMap f β β' σ h) (pullback.snd _ _) (pullback.snd _ _)
    (Spec.map (CommRingCat.ofHom σ)) :=
  isPullback_stage (by rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, h]) _ (stageMap_fst ..)
    (stageMap_snd ..)

theorem stageMap_comp {B'' : Type} [CommRing B''] (β'' : D →+* B'') (τ : B' →+* B'')
    (h' : τ.comp β' = β'') (υ : B →+* B'') (hυ : τ.comp σ = υ) (h'' : υ.comp β = β'') :
    stageMap f β' β'' τ h' ≫ stageMap f β β' σ h = stageMap f β β'' υ h'' := by
  subst hυ
  refine eq_stageMap _ _ _ _ _ _ ?_ ?_
  · rw [Category.assoc, stageMap_fst, stageMap_fst]
  · rw [Category.assoc, stageMap_snd, stageMap_snd_assoc, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp]

end StageMap

/-- If a cover extends along a composite, it extends along the first map. -/
theorem Extends.of_comp {X X' X'' P : Scheme.{0}} {b : X' ⟶ X} {c : X'' ⟶ X'} {r : P ⟶ X''}
    (h : Extends (c ≫ b) r) : Extends c r := by
  obtain ⟨Y, q, _, _, j, hj⟩ := h
  exact ⟨_, pullback.snd q b, inferInstance, inferInstance, _, isPullback_lift hj⟩

section

variable {D F K : Type} [CommRing D] [IsDomain D] [IsLocalRing D] [IsNoetherianRing D] [Field F]
  [Algebra D F] [IsFractionRing D F] [Field K] [Algebra F K] [Algebra D K] [IsScalarTower D F K]
  [Algebra.IsAlgebraic F K]

omit [IsDomain D] [IsLocalRing D] [IsNoetherianRing D] in
/-- The finite levels of the valuation ring `W`. -/
theorem isDiscreteUnion_adjoin (W : ValuationSubring K) (t : Finset K)
    (h : ∀ E : IntermediateField F K, FiniteDimensional F E → (t : Set K) ⊆ E →
      IsDiscreteValuationRing (W.comap (algebraMap E K))) :
    IsDiscreteUnion fun s : Finset K ↦ (IntermediateField.adjoin F
      ((s : Set K) ∪ t)).toSubfield.toSubring.comap W.subtype where
  mono s s' h w hw := by
    exact IntermediateField.adjoin.mono F _ _
      (Set.union_subset_union_left _ (Finset.coe_subset.mpr h)) hw
  exists_mem w := ⟨{(w : K)}, IntermediateField.subset_adjoin F _ (by simp)⟩
  isDiscreteValuationRing s := by
    let E := IntermediateField.adjoin F ((s : Set K) ∪ t)
    have : FiniteDimensional F E := by
      have : Finite ((s : Set K) ∪ t : Set K) := (s.finite_toSet.union t.finite_toSet).to_subtype
      exact IntermediateField.finiteDimensional_adjoin fun x _ ↦
        (Algebra.IsAlgebraic.isAlgebraic (R := F) x).isIntegral
    have := h E this (Set.subset_union_right.trans (IntermediateField.subset_adjoin F _))
    let e : W.comap (algebraMap E K) ≃+* (E.toSubfield.toSubring.comap W.subtype) :=
      { toFun := fun x ↦ ⟨⟨(x.1 : K), x.2⟩, x.1.2⟩
        invFun := fun x ↦ ⟨⟨(x.1 : K), x.2⟩, x.1.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl
        map_add' := fun _ _ ↦ rfl }
    exact IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e
  isUnit s x hx := by
    obtain ⟨y, hy⟩ := hx.exists_right_inv
    have hy' : ((x : W) : K) * (y : K) = 1 := congrArg Subtype.val hy
    refine IsUnit.of_mul_eq_one ⟨y, ?_⟩ (Subtype.ext hy)
    change (y : K) ∈ IntermediateField.adjoin F ((s : Set K) ∪ t)
    rw [eq_inv_of_mul_eq_one_right hy']
    exact inv_mem x.2

variable [IsAlgClosed K]

variable (F) in
include F in
/-- The extension over a strictly henselian ring `B` with `D ⊆ B ⊆ K`. -/
theorem exists_extends_of_isAlgebraic (V : ValuationSubring K) (g : D →+* V) [IsLocalHom g]
    (hg : ∀ d, (g d : K) = algebraMap D K d) {X : Scheme.{0}} (f : X ⟶ Spec (.of D)) [IsProper f]
    [Smooth f] {P : Scheme.{0}} (r : P ⟶ pullback f (Spec.map (CommRingCat.ofHom (algebraMap D K))))
    [IsFinite r] [Etale r] [Surjective r] {G : Type} [Group G] [Finite G] {a : G → (P ⟶ P)}
    (ht : IsTorsorAction r a) (hG : IsUnit (Nat.card G : D)) :
    ∃ (B : Type) (_ : CommRing B) (β : D →+* B) (σ : B →+* K) (h : σ.comp β = algebraMap D K),
      (∀ b, σ b ∈ V) ∧ Extends (stageMap f β (algebraMap D K) σ h) r := by
  have hint (z : K) (hz : IsIntegral D z) : z ∈ V := by
    obtain ⟨p, hp, hz⟩ := hz
    have hz' : IsIntegral V z := ⟨p.map g, hp.map g, by
      have : (algebraMap V K).comp g = algebraMap D K := RingHom.ext hg
      rw [Polynomial.eval₂_map, this, hz]⟩
    obtain ⟨v, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hz'
    exact v.2
  by_cases hD : IsField D
  · refine ⟨K, inferInstance, algebraMap D K, RingHom.id K, rfl, fun b ↦ hint _ ?_, ?_⟩
    · let := hD.toField
      have : Algebra.IsAlgebraic D K := (IsFractionRing.comap_isAlgebraic_iff (A := D) (K := F)
        (C := K)).mpr inferInstance
      exact (Algebra.IsAlgebraic.isAlgebraic (R := D) b).isIntegral
    · have : 𝟙 _ = stageMap f (algebraMap D K) (algebraMap D K) (RingHom.id K) rfl :=
        eq_stageMap _ _ _ _ _ _ (Category.id_comp _)
          ((Category.id_comp _).trans ((congrArg _ (Spec.map_id _)).trans
              (Category.comp_id _)).symm)
      rw [← this]
      exact ⟨P, r, inferInstance, inferInstance, 𝟙 _, .of_horiz_isIso ⟨by simp⟩⟩
  obtain ⟨W, hW, t, hWt⟩ := exists_valuationSubring_discrete (F := F) hD V g hg
  let R := fun s : Finset K ↦ (IntermediateField.adjoin F
      ((s : Set K) ∪ t)).toSubfield.toSubring.comap W.subtype
  have hR : IsDiscreteUnion R := isDiscreteUnion_adjoin W t hWt
  let C := integralClosure D K
  let ηW : C →+* W := C.val.toRingHom.codRestrict W.toSubring fun z ↦ (hW z z.2).1
  let ηV : C →+* V := C.val.toRingHom.codRestrict V.toSubring fun z ↦ hint z z.2
  let 𝔮 : Ideal C := (IsLocalRing.maximalIdeal V).comap ηV
  have h𝔮 (z : C) : ηW z ∈ IsLocalRing.maximalIdeal W ↔ z ∈ 𝔮 := (hW z z.2).2.2
  let γ : D →+* W := ηW.comp (algebraMap D C)
  have hγ (s : Finset K) (d : D) : γ d ∈ R s := by
    change algebraMap D K d ∈ IntermediateField.adjoin F ((s : Set K) ∪ t)
    rw [IsScalarTower.algebraMap_apply D F K]
    exact IntermediateField.algebraMap_mem _ _
  obtain ⟨b, hb₁, hb₂, hb⟩ := exists_extends_of_isDiscreteUnion (K := K) hR γ hγ f
    (IsPullback.of_hasPullback f (Spec.map (CommRingCat.ofHom (algebraMap D K)))) ht (by
      have := hG.map γ
      rwa [map_natCast] at this)
  obtain rfl := eq_stageMap f γ (algebraMap D K) (algebraMap W K) rfl b hb₁ hb₂
  obtain ⟨PW, rW, _, _, j, hj⟩ := hb
  -- the strictly henselian ring `B`
  let B := Localization.AtPrime 𝔮
  have hC : Deep.IsAIC C := Deep.IsAIC.of_isIntegrallyClosedIn (S := K)
    ((Deep.IsAIC.iff_isAlgClosed K).mpr inferInstance)
  have hB : Deep.IsAIC B := hC.localization 𝔮.primeCompl B
  have : StrictHenselian B := hB.strictHenselian
  have : StrictHenselian W := Deep.strictHenselian_val W
  have : IsAlgClosed (IsLocalRing.ResidueField W) := (Deep.aic_val W).residueField
  have hθ (s : 𝔮.primeCompl) : IsUnit (ηW s) := by
    by_contra h
    exact s.2 ((h𝔮 s).mp h)
  let θ : B →+* W := IsLocalization.lift (M := 𝔮.primeCompl) hθ
  have : IsLocalHom θ := ⟨fun x hx ↦ by
    obtain ⟨z, s, rfl⟩ := IsLocalization.exists_mk'_eq 𝔮.primeCompl x
    rw [IsLocalization.lift_mk'] at hx
    have hz : IsUnit (ηW z) := isUnit_of_mul_isUnit_left hx
    refine (IsLocalization.AtPrime.isUnit_mk'_iff B 𝔮 z s).mpr fun h ↦ ?_
    exact (h𝔮 z).mpr h hz⟩
  let β : D →+* B := (algebraMap C B).comp (algebraMap D C)
  have hθβ : θ.comp β = γ := RingHom.ext fun d ↦ IsLocalization.lift_eq hθ _
  have hσβ : ((algebraMap W K).comp θ).comp β = algebraMap D K := by
    rw [RingHom.comp_assoc, hθβ]
    rfl
  refine ⟨B, inferInstance, β, (algebraMap W K).comp θ, hσβ, fun x ↦ ?_, ?_⟩
  · obtain ⟨z, s, rfl⟩ := IsLocalization.exists_mk'_eq 𝔮.primeCompl x
    have hs : IsUnit (ηV s) := by
      by_contra h
      exact s.2 h
    obtain ⟨v, hv⟩ := hs.exists_right_inv
    have hv' : ((s : C) : K) * (v : K) = 1 := congrArg Subtype.val hv
    have : ((algebraMap W K).comp θ) (IsLocalization.mk' B z s) = ((ηV z * v : V) : K) := by
      have h₁ : ((algebraMap W K).comp θ) (IsLocalization.mk' B z s) * ((s : C) : K) = (z : K) := by
        have h := congrArg ((algebraMap W K).comp θ) (IsLocalization.mk'_spec B z s)
        rw [map_mul] at h
        have h₂ (y : C) : ((algebraMap W K).comp θ) (algebraMap C B y) = (y : K) :=
          congrArg (algebraMap W K) (IsLocalization.lift_eq hθ y)
        rwa [h₂, h₂] at h
      calc _ = ((algebraMap W K).comp θ) (IsLocalization.mk' B z s) * (((s : C) : K) * v) := by
            rw [hv', mul_one]
        _ = _ := by rw [← mul_assoc, h₁]; rfl
    rw [this]
    exact (ηV z * v).2
  · rw [← stageMap_comp f β γ θ hθβ (algebraMap D K) (algebraMap W K) rfl _ rfl hσβ]
    exact Extends.trans hj (extends_of_isLocalHom θ (pullback.snd _ _)
      (isPullback_stageMap f β γ θ hθβ) rW)

end

/-- **Extension of torsors over valuation rings** which dominate a Noetherian local domain. -/
theorem extends_valuationSubring {D L : Type} [CommRing D] [IsDomain D] [IsLocalRing D]
    [IsNoetherianRing D] [Field L] [IsAlgClosed L] (V : ValuationSubring L) (g : D →+* V)
    [IsLocalHom g] (hg : Function.Injective g) {X : Scheme.{0}} (f : X ⟶ Spec (.of D)) [IsProper f]
    [Smooth f] {P : Scheme.{0}}
    (r : P ⟶ pullback f (Spec.map (CommRingCat.ofHom (V.subtype.comp g))))
    [IsFinite r] [Etale r] [Surjective r] {G : Type} [Group G] [Finite G] {a : G → (P ⟶ P)}
    (ht : IsTorsorAction r a) (hG : IsUnit (Nat.card G : D)) :
    Extends (stageMap f g (V.subtype.comp g) V.subtype rfl) r := by
  let F := FractionRing D
  have hinj : Function.Injective (V.subtype.comp g) := Subtype.val_injective.comp hg
  let _ : Algebra D L := (V.subtype.comp g).toAlgebra
  let _ : Algebra F L := (IsFractionRing.lift hinj).toAlgebra
  have : IsScalarTower D F L := .of_algebraMap_eq fun d ↦
      (IsFractionRing.lift_algebraMap hinj d).symm
  let K := algebraicClosure F L
  have : IsAlgClosure F K := algebraicClosure.isAlgClosure F L
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed F
  have : Algebra.IsAlgebraic F K := IsAlgClosure.isAlgebraic
  let ι : K →+* L := algebraMap K L
  have hι : ι.comp (algebraMap D K) = V.subtype.comp g := rfl
  let b := stageMap f (algebraMap D K) (V.subtype.comp g) ι hι
  have hb : IsPullback b (pullback.snd _ _) (pullback.snd _ _) (Spec.map (CommRingCat.ofHom ι)) :=
    isPullback_stageMap f (algebraMap D K) (V.subtype.comp g) ι hι
  -- descent to `K`
  obtain ⟨P₀, r₀, _, _, j, hj⟩ := extends_of_isAlgClosed (pullback.snd _ _) hb r
  have : GeometricallyConnected b := MorphismProperty.of_isPullback (P := @GeometricallyConnected)
    hb.flip (geometricallyConnected_of_isAlgClosed ι)
  have hflat : Flat (Spec.map (CommRingCat.ofHom ι)) :=
    Flat.SpecMap_iff.mpr (Module.Flat.of_free (R := K) (M := L))
  have : Flat b := MorphismProperty.of_isPullback (P := @Flat) hb.flip hflat
  have hs : Surjective (Spec.map (CommRingCat.ofHom ι)) :=
    ⟨fun y ↦ ⟨IsLocalRing.closedPoint L, Subsingleton.elim _ _⟩⟩
  have : Surjective b := MorphismProperty.of_isPullback (P := @Surjective) hb.flip hs
  have : UniversallyOpen b := MorphismProperty.of_isPullback (P := @UniversallyOpen) hb.flip
    inferInstance
  obtain ⟨a₀, ha₀⟩ := IsTorsorAction.exists_descent
    (controlsCovers_of_geometricallyConnected b) hj ht
  have : Surjective r₀ := by
    have : Surjective (j ≫ r₀) := by rw [hj.w]; infer_instance
    exact Surjective.of_comp j r₀
  -- extension over `B`
  let g' : D →+* V.comap ι := (algebraMap D K).codRestrict (V.comap ι).toSubring fun d ↦ (g d).2
  have : IsLocalHom g' := ⟨fun d hd ↦ by
    let e : V.comap ι →+* V := (ι.comp (V.comap ι).subtype).codRestrict V.toSubring fun x ↦ x.2
    exact isUnit_of_map_unit g d (hd.map e)⟩
  obtain ⟨B, _, β, σ, hσ, hσV, hB⟩ := exists_extends_of_isAlgebraic F (V.comap ι) g'
    (fun _ ↦ rfl) f r₀ ha₀ hG
  let τ : B →+* V := (ι.comp σ).codRestrict V.toSubring hσV
  have hτ : τ.comp β = g := RingHom.ext fun d ↦ Subtype.ext (congrArg ι (RingHom.congr_fun hσ d))
  have h := Extends.trans hj hB
  rw [stageMap_comp f β _ σ hσ (V.subtype.comp g) ι hι (ι.comp σ) rfl (by
    rw [RingHom.comp_assoc, hσ, hι]), ← stageMap_comp f β g τ hτ (V.subtype.comp g) V.subtype rfl
      (ι.comp σ) rfl] at h
  exact h.of_comp

end SectionConjecture.Standard.CoverSpecialization
