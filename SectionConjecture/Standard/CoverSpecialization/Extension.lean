import SectionConjecture.Standard.AbelianSchemeSections.Residue
import SectionConjecture.Standard.BranchPurity
import SectionConjecture.Standard.CoverSpecialization.GenericPoints
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.AlgebraicGeometry.Scheme.RegularLocalRing

/-!
# Extension of torsors over valuation rings

Let `W` be a valuation ring of an algebraically closed field `K` which is a union of discrete
valuation rings `R i`, let `X` be a smooth `W`-scheme defined over all `R i`, and `P` a torsor over
`X_K` under a finite group of order invertible in `W`. Then `P` extends to a finite étale cover of
`X` (`exists_extends_of_isDiscreteUnion`).

Indeed, `P` extends to an open subscheme which contains the generic points of the special fibre.
This extension is defined over some `R i`, where the open subscheme contains all points of
codimension at most one, and we apply purity of the branch locus to the regular scheme `X_{R i}`.
-/

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace

namespace SectionConjecture.Standard.CoverSpecialization

-- Keep the category instance for arrows after importing the purity theorems.
attribute [local instance high] CategoryStruct.toQuiver

/-- The points of codimension at most one on the special fibre of a smooth scheme over a discrete
valuation ring are its generic points. -/
theorem eq_of_specializes_of_ringKrullDim_le_one {R : Type} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {X : Scheme.{0}} (p : X ⟶ Spec (.of R)) [Smooth p]
    {x ξ : X} (hξx : ξ ⤳ x) (hξ : p ξ = IsLocalRing.closedPoint R)
    (hdim : ringKrullDim (X.presheaf.stalk x) ≤ 1) : ξ = x := by
  have : IsRegularLocalRing (X.presheaf.stalk x) :=
    TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth p x
  have : IsDomain (X.presheaf.stalk x) := IsRegularLocalRing.isDomain _
  have : Ring.KrullDimLE 1 (X.presheaf.stalk x) := (Ring.krullDimLE_iff (n := 1)).mpr hdim
  obtain ⟨𝔭, h𝔭⟩ : ξ ∈ Set.range (X.fromSpecStalk x) := by
    rw [Scheme.range_fromSpecStalk]
    exact hξx
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (X.fromSpecStalk x ≫ p)
  have hφf : φ.hom.Flat := by
    rw [← Flat.SpecMap_iff, hφ]
    infer_instance
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have h𝔭' : Spec.map φ 𝔭 = IsLocalRing.closedPoint R := by
    rw [hφ, ← hξ, ← h𝔭]
    rfl
  have hπ𝔭 : φ π ∈ 𝔭.asIdeal := by
    have h : π ∈ (Spec.map φ 𝔭).asIdeal := by
      rw [h𝔭']
      exact hπ.not_isUnit
    exact h
  have hπ0 : φ π ≠ 0 := by
    algebraize [φ.hom]
    intro h
    have : π • (1 : X.presheaf.stalk x) = 0 := by
      rw [Algebra.smul_def, mul_one]
      exact h
    exact (smul_eq_zero.mp this).elim hπ.ne_zero one_ne_zero
  have hmax : 𝔭.asIdeal.IsMaximal := by
    have : 𝔭.asIdeal ≠ ⊥ := fun h ↦ hπ0 (by simpa [h] using hπ𝔭)
    exact (Ring.krullDimLE_one_iff_of_noZeroDivisors.mp ‹_› _ this 𝔭.isPrime)
  have : 𝔭 = IsLocalRing.closedPoint _ :=
    PrimeSpectrum.ext (IsLocalRing.eq_maximalIdeal hmax)
  rw [← h𝔭, this]
  exact X.fromSpecStalk_closedPoint

/-- A point of the spectrum of a discrete valuation ring `R` other than the closed point is the
image of the point of `Spec K`, for every field `K` which contains `R`. -/
theorem eq_map_closedPoint {R K : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] (φ : R →+* K) (hφ : Function.Injective φ) (x : PrimeSpectrum R)
    (hx : x ≠ IsLocalRing.closedPoint R) :
    x = PrimeSpectrum.comap φ (IsLocalRing.closedPoint K) := by
  refine PrimeSpectrum.ext ?_
  have h₁ : x.asIdeal = ⊥ := by
    by_contra h
    exact hx (PrimeSpectrum.ext (IsLocalRing.eq_maximalIdeal (x.isPrime.isMaximal h)))
  have h₂ : (PrimeSpectrum.comap φ (IsLocalRing.closedPoint K)).asIdeal = ⊥ := by
    change (IsLocalRing.maximalIdeal K).comap φ = ⊥
    rw [IsLocalRing.maximalIdeal_eq_bot, ← RingHom.ker_eq_comap_bot]
    exact (RingHom.injective_iff_ker_eq_bot φ).mp hφ
  rw [h₁, h₂]

section Tower

open OAI.NumberTheory.Transcendence.Spread OAI.NumberTheory.Transcendence

variable {W I B : Type} [CommRing W] [Preorder I] [IsDirectedOrder I] [Nonempty I]
  {R : I → Subring W} (hR : Monotone R) (hRW : ∀ w, ∃ i, w ∈ R i) [CommRing B] (β : B →+* W)
  (hβ : ∀ i b, β b ∈ R i) {X : Scheme.{0}} (f : X ⟶ Spec (.of B)) [QuasiCompact f]
  [QuasiSeparated f]

/-- The morphisms from the spectra of `R i` and `W` to the spectrum of `B`. -/
noncomputable def unionCone (j : WithTop I) : (RingTower.union R hR).spec.obj j ⟶ Spec (.of B) :=
  Spec.map (WithTop.recTopCoe (C := fun j ↦ (CommRingCat.of B) ⟶ (RingTower.union R hR).obj j)
    (CommRingCat.ofHom β) (fun c ↦ CommRingCat.ofHom (β.codRestrict (R c) (hβ c))) j)

omit [IsDirectedOrder I] [Nonempty I] in
theorem natural_unionCone : (RingTower.union R hR).spec.Natural
    (Tower.const _ (Spec (.of B))) (unionCone hR β hβ) := by
  intro i j hij
  change Spec.map _ ≫ Spec.map _ = _ ≫ 𝟙 _
  rw [← Spec.map_comp, Category.comp_id]
  refine congrArg Spec.map ?_
  induction j using WithTop.recTopCoe with
  | top =>
    induction i using WithTop.recTopCoe with
    | top => exact (congrArg (_ ≫ ·) ((RingTower.union R hR).map_refl _)).trans (Category.comp_id _)
    | coe i => rfl
  | coe j =>
    induction i using WithTop.recTopCoe with
    | top => exact (WithTop.not_top_le_coe j hij).elim
    | coe i => rfl

include hR hRW

/-- Finite étale covers over a union of rings descend. -/
theorem exists_finiteEtale_stage_union {X' P : Scheme.{0}}
    {i : X' ⟶ X} {f' : X' ⟶ Spec (.of W)}
    (h : IsPullback i f' f (Spec.map (CommRingCat.ofHom β)))
    (r : P ⟶ X') [IsFinite r] [Etale r] :
    ∃ (c : I) (b : X' ⟶ pullback f (Spec.map (CommRingCat.ofHom (β.codRestrict (R c) (hβ c))))),
      b ≫ pullback.fst _ _ = i ∧
      b ≫ pullback.snd _ _ = f' ≫ Spec.map (CommRingCat.ofHom (R c).subtype) ∧ Extends b r := by
  let S := RingTower.union R hR
  have : S.Good := RingTower.good_union R hR hRW
  exact exists_finiteEtale_stage_of_base S.spec
    (B := Spec (.of B)) (unionCone hR β hβ) (natural_unionCone hR β hβ) f h r

theorem exists_opens_stage_unionCone (U : (pullback f (unionCone hR β hβ ⊤)).Opens)
    (hU : IsCompact (U : Set ↥(pullback f (unionCone hR β hβ ⊤)))) :
    ∃ (c : I) (V : (pullback f (unionCone hR β hβ c)).Opens)
      (m : pullback f (unionCone hR β hβ ⊤) ⟶ pullback f (unionCone hR β hβ c)),
      IsCompact (V : Set ↥(pullback f (unionCone hR β hβ c))) ∧
      m ≫ pullback.fst _ _ = pullback.fst _ _ ∧
      m ≫ pullback.snd _ _ = pullback.snd _ _ ≫ (RingTower.union R hR).spec.map le_top ∧
      m ⁻¹ᵁ V = U := by
  let S := RingTower.union R hR
  have : S.Good := RingTower.good_union R hR hRW
  let g := unionCone hR β hβ
  have hg : S.spec.Natural (Tower.const _ (Spec (.of B))) g := natural_unionCone hR β hβ
  let T := Tower.pb (Tower.cartesian_const f).natural hg
  have hT : T.Cartesian S.spec (fun j ↦ pullback.snd f (g j)) :=
    Tower.Cartesian.pb_snd hg (Tower.cartesian_const f)
  have : T.Good := hT.good_of_qcqs
    (fun j ↦ inferInstanceAs (QuasiCompact (pullback.snd f (g j))))
    (fun j ↦ inferInstanceAs (QuasiSeparated (pullback.snd f (g j))))
  obtain ⟨j, hj, H⟩ := eventually_stages.mp (T.descends_open U hU)
  obtain ⟨V, hV, hVU⟩ := H j le_rfl
  obtain ⟨c, rfl⟩ := WithTop.ne_top_iff_exists.mp hj
  have hw := Tower.natural_pb_fst (Tower.cartesian_const f).natural hg
    (le_top (a := (c : WithTop I)))
  exact ⟨c, V, T.map le_top, hV, hw.trans (Category.comp_id _), hT.w le_top, hVU⟩

/-- Quasi-compact open subsets over a union of rings descend. -/
theorem exists_opens_stage_union (U : (pullback f (Spec.map (CommRingCat.ofHom β))).Opens)
    (hU : IsCompact (U : Set ↥(pullback f (Spec.map (CommRingCat.ofHom β))))) :
    ∃ (c : I) (V : (pullback f
        (Spec.map (CommRingCat.ofHom (β.codRestrict (R c) (hβ c))))).Opens)
      (m : pullback f (Spec.map (CommRingCat.ofHom β)) ⟶ pullback f
        (Spec.map (CommRingCat.ofHom (β.codRestrict (R c) (hβ c))))),
      IsCompact (V : Set ↥(pullback f
        (Spec.map (CommRingCat.ofHom (β.codRestrict (R c) (hβ c)))))) ∧
      m ≫ pullback.fst _ _ = pullback.fst _ _ ∧
      m ≫ pullback.snd _ _ = pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom (R c).subtype) ∧
      m ⁻¹ᵁ V = U :=
  exists_opens_stage_unionCone hR hRW β hβ f U hU

end Tower

/-- An open immersion does not change under base change of the base. -/
theorem isPullback_stage {S S' S'' X : Scheme.{0}} {f : X ⟶ S} {g : S' ⟶ S} {h : S'' ⟶ S'}
    {g' : S'' ⟶ S} (hg : h ≫ g = g') (m : pullback f g' ⟶ pullback f g)
    (h₁ : m ≫ pullback.fst _ _ = pullback.fst _ _)
    (h₂ : m ≫ pullback.snd _ _ = pullback.snd _ _ ≫ h) :
    IsPullback m (pullback.snd _ _) (pullback.snd _ _) h := by
  subst hg
  refine IsPullback.of_right (h₁₂ := pullback.fst f g) (h₂₂ := g) (v₁₃ := f) ?_ h₂
    (IsPullback.of_hasPullback f g)
  rw [h₁]
  exact IsPullback.of_hasPullback f (h ≫ g)

/-- Restricting an open immersion to its range. -/
theorem Extends.opensRange {Z X P : Scheme.{0}} (k : Z ⟶ X) [IsOpenImmersion k] {q : P ⟶ Z}
    (h : Extends k.opensRange.ι (q ≫ k.isoOpensRange.hom)) : Extends k q := by
  obtain ⟨Y, q', h₁, h₂, j, hj⟩ := h
  refine ⟨Y, q', h₁, h₂, j, ?_⟩
  exact .of_iso hj (Iso.refl _) (Iso.refl _) k.isoOpensRange.symm (Iso.refl _) (by simp) (by simp)
    (by simp) (by simp)

section

variable {W K I : Type} [CommRing W] [IsDomain W] [ValuationRing W] [Field K] [IsAlgClosed K]
  [Algebra W K] [IsFractionRing W K] [Preorder I] [IsDirectedOrder I] [Nonempty I]
  {R : I → Subring W} (hR : IsDiscreteUnion R) {D : Type} [CommRing D] (γ : D →+* W)
  (hγ : ∀ i d, γ d ∈ R i) {X₀ : Scheme.{0}} (f : X₀ ⟶ Spec (.of D)) [Smooth f] [QuasiCompact f]
  [QuasiSeparated f]

include hR hγ

/-- **Extension of torsors over valuation rings.** -/
theorem exists_extends_of_isDiscreteUnion {XK P : Scheme.{0}} {b₀ : XK ⟶ X₀}
    {pK : XK ⟶ Spec (.of K)}
    (hb : IsPullback b₀ pK f (Spec.map (CommRingCat.ofHom ((algebraMap W K).comp γ))))
    {r : P ⟶ XK} [IsFinite r] [Etale r] [Surjective r] {G : Type} [Group G] [Finite G]
    {a : G → (P ⟶ P)} (ht : IsTorsorAction r a) (hG : IsUnit (Nat.card G : W)) :
    ∃ b : XK ⟶ pullback f (Spec.map (CommRingCat.ofHom γ)), b ≫ pullback.fst _ _ = b₀ ∧
      b ≫ pullback.snd _ _ = pK ≫ Spec.map (CommRingCat.ofHom (algebraMap W K)) ∧ Extends b r := by
  let X := pullback f (Spec.map (CommRingCat.ofHom γ))
  let p : X ⟶ Spec (.of W) := pullback.snd _ _
  have hw : pK ≫ Spec.map (CommRingCat.ofHom ((algebraMap W K).comp γ)) =
      (pK ≫ Spec.map (CommRingCat.ofHom (algebraMap W K))) ≫ Spec.map (CommRingCat.ofHom γ) := by
    rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
  let b : XK ⟶ X := pullback.lift b₀ (pK ≫ Spec.map (CommRingCat.ofHom (algebraMap W K)))
    (by rw [hb.w, hw])
  have hb₁ : b ≫ pullback.fst _ _ = b₀ := pullback.lift_fst ..
  have hb₂ : b ≫ p = pK ≫ Spec.map (CommRingCat.ofHom (algebraMap W K)) := pullback.lift_snd ..
  refine ⟨b, hb₁, hb₂, ?_⟩
  have hbp : IsPullback b pK p (Spec.map (CommRingCat.ofHom (algebraMap W K))) := by
    refine IsPullback.of_right (h₁₂ := pullback.fst _ _) (h₂₂ := Spec.map (CommRingCat.ofHom γ))
      (v₁₃ := f) ?_ hb₂ (IsPullback.of_hasPullback f _)
    rw [hb₁, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact hb
  -- the generic fibre is open
  obtain ⟨ϖ, hϖ0, hϖ⟩ := hR.exists_ne_zero
  have : IsLocalization.Away ϖ K := hR.isLocalizationAway K hϖ0 hϖ
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap W K))) :=
    IsOpenImmersion.of_isLocalization ϖ
  have : IsOpenImmersion b := MorphismProperty.of_isPullback (P := @IsOpenImmersion) hbp.flip
    inferInstance
  have : QuasiCompact pK := MorphismProperty.of_isPullback (P := @QuasiCompact) hb inferInstance
  have : CompactSpace XK := QuasiCompact.compactSpace_of_compactSpace pK
  -- extension to an open subscheme
  obtain ⟨T, hT, hval, hgen⟩ := exists_finite_genericPoints hR γ hγ f
  obtain ⟨U, l, hUc, hTU, hl, V, q, hq₁, hq₂, jV, hV⟩ :=
    exists_opens_extension hbp ht hG T hT hval
  -- descent of the open subscheme
  obtain ⟨c₀, V₀, m₀, hV₀, hm₁, hm₂, rfl⟩ :=
      exists_opens_stage_union hR.mono hR.exists_mem γ hγ f U hUc
  -- descent of the cover
  let R' : Set.Ici c₀ → Subring W := fun i ↦ R i
  have hR'm : Monotone R' := fun _ _ h ↦ hR.mono h
  have hR'e (w : W) : ∃ i, w ∈ R' i := by
    obtain ⟨i, hi⟩ := hR.exists_mem w
    obtain ⟨k, hk, hk'⟩ := exists_ge_ge c₀ i
    exact ⟨⟨k, hk⟩, hR.mono hk' hi⟩
  have hβ (i : Set.Ici c₀) (x : R c₀) : (R c₀).subtype x ∈ R' i := hR.mono i.2 x.2
  have hm : IsPullback m₀ p (pullback.snd _ _) (Spec.map (CommRingCat.ofHom (R c₀).subtype)) :=
    isPullback_stage (by rw [← Spec.map_comp]; rfl) m₀ hm₁ hm₂
  have hU₀ := (isPullback_morphismRestrict m₀ V₀).paste_vert hm
  have : CompactSpace V₀ := isCompact_iff_compactSpace.mp hV₀
  have : IsDirectedOrder (Set.Ici c₀) := ⟨fun i j ↦ by
    obtain ⟨k, hk, hk'⟩ := exists_ge_ge i.1 j.1
    exact ⟨⟨k, le_trans i.2 hk⟩, hk, hk'⟩⟩
  obtain ⟨⟨c, hc⟩, b₁, hb₁₁, hb₁₂, V₁, q₁, _, _, j₁, hj₁⟩ :=
    exists_finiteEtale_stage_union hR'm hR'e (R c₀).subtype hβ (V₀.ι ≫ pullback.snd f _) hU₀ q
  let ι : R c₀ →+* R c := (R c₀).subtype.codRestrict (R c) (hβ ⟨c, hc⟩)
  let Xc := pullback f (Spec.map (CommRingCat.ofHom (γ.codRestrict (R c) (hγ c))))
  let pc : Xc ⟶ Spec (.of (R c)) := pullback.snd _ _
  have := hR.isDiscreteValuationRing c
  have := hR.isLocalHom c
  -- the morphisms `X ⟶ X_c ⟶ X_{c₀}`
  let m : X ⟶ Xc :=
      pullback.lift (pullback.fst _ _) (p ≫ Spec.map (CommRingCat.ofHom (R c).subtype))
    (by rw [Category.assoc, ← Spec.map_comp]; exact pullback.condition)
  have hmf : m ≫ pullback.fst _ _ = pullback.fst _ _ := pullback.lift_fst ..
  have hms : m ≫ pc = p ≫ Spec.map (CommRingCat.ofHom (R c).subtype) := pullback.lift_snd ..
  have hmp : IsPullback m p pc (Spec.map (CommRingCat.ofHom (R c).subtype)) :=
    isPullback_stage (by rw [← Spec.map_comp]; rfl) m hmf hms
  let t : Xc ⟶ pullback f (Spec.map (CommRingCat.ofHom (γ.codRestrict (R c₀) (hγ c₀)))) :=
    pullback.lift (pullback.fst _ _) (pc ≫ Spec.map (CommRingCat.ofHom ι))
      (by rw [Category.assoc, ← Spec.map_comp]; exact pullback.condition)
  have htf : t ≫ pullback.fst _ _ = pullback.fst _ _ := pullback.lift_fst ..
  have hts : t ≫ pullback.snd _ _ = pc ≫ Spec.map (CommRingCat.ofHom ι) := pullback.lift_snd ..
  have htp : IsPullback t pc (pullback.snd _ _) (Spec.map (CommRingCat.ofHom ι)) :=
    isPullback_stage (by rw [← Spec.map_comp]; rfl) t htf hts
  -- the open subscheme at stage `c`
  let Z := pullback (V₀.ι ≫ pullback.snd f _) (Spec.map (CommRingCat.ofHom ι))
  let k : Z ⟶ Xc := htp.lift (pullback.fst _ _ ≫ V₀.ι) (pullback.snd _ _)
    (by rw [Category.assoc]; exact pullback.condition)
  have hkt : k ≫ t = pullback.fst _ _ ≫ V₀.ι := htp.lift_fst _ _ _
  have hks : k ≫ pc = pullback.snd _ _ := htp.lift_snd _ _ _
  have hkp : IsPullback (pullback.fst _ _) k V₀.ι t := by
    refine IsPullback.of_bot (v₂₁ := pc) (v₂₂ := pullback.snd _ _)
      (h₃₁ := Spec.map (CommRingCat.ofHom ι)) ?_ hkt.symm htp
    rw [hks]
    exact IsPullback.of_hasPullback _ _
  have : IsOpenImmersion k := MorphismProperty.of_isPullback (P := @IsOpenImmersion) hkp
    inferInstance
  have hbk : b₁ ≫ k = (m₀ ⁻¹ᵁ V₀).ι ≫ m := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, hmf, ← htf, reassoc_of% hkt, reassoc_of% hb₁₁,
        morphismRestrict_ι_assoc, hm₁]
    · change (b₁ ≫ k) ≫ pc = ((m₀ ⁻¹ᵁ V₀).ι ≫ m) ≫ pc
      rw [Category.assoc, Category.assoc, hks, hms, hb₁₂, Category.assoc]
  have hmU {x : X} (hx : x ∈ m₀ ⁻¹ᵁ V₀) : m x ∈ k.opensRange :=
    ⟨b₁ ⟨x, hx⟩, congrArg (fun f : (m₀ ⁻¹ᵁ V₀).toScheme ⟶ Xc ↦ f ⟨x, hx⟩) hbk⟩
  -- purity
  have : CompactSpace Xc := QuasiCompact.compactSpace_of_compactSpace pc
  have : IsLocallyNoetherian Xc := LocallyOfFiniteType.isLocallyNoetherian pc
  have : IsNoetherian Xc := {}
  have hcodim (x : Xc) (hx : ringKrullDim (Xc.presheaf.stalk x) ≤ 1) : x ∈ k.opensRange := by
    by_cases hxc : pc x = IsLocalRing.closedPoint (R c)
    · obtain ⟨y, rfl, hy⟩ := Scheme.exists_preimage_of_isPullback hmp x (IsLocalRing.closedPoint W)
        (hxc.trans (IsLocalRing.comap_closedPoint (algebraMap (R c) W)).symm)
      obtain ⟨ξ, hξT, hξy, hξ⟩ := hgen y hy
      have h₁ : m ξ ⤳ m y := hξy.map m.continuous
      have h₂ : pc (m ξ) = IsLocalRing.closedPoint (R c) := by
        have : pc (m ξ) = Spec.map (CommRingCat.ofHom (R c).subtype) (p ξ) :=
          congrArg (fun f : X ⟶ _ ↦ f ξ) hms
        rw [this]
        exact (congrArg _ hξ).trans (IsLocalRing.comap_closedPoint (algebraMap (R c) W))
      rw [← eq_of_specializes_of_ringKrullDim_le_one pc h₁ h₂ hx]
      exact hmU (hTU hξT)
    · obtain ⟨z, hz, -⟩ := Scheme.exists_preimage_of_isPullback (hbp.paste_horiz hmp) x
        (IsLocalRing.closedPoint K) (by
          rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
          exact eq_map_closedPoint ((algebraMap W K).comp (R c).subtype)
            ((IsFractionRing.injective W K).comp (R c).subtype_injective) (pc x) hxc)
      have : b z ∈ m₀ ⁻¹ᵁ V₀ := by
        rw [← hl]
        exact (l z).2
      rw [← hz]
      exact hmU this
  have hpur : Extends k.opensRange.ι (q₁ ≫ k.isoOpensRange.hom) :=
    exists_finiteEtale_isPullback_of_codim_two
      (TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth pc) _ hcodim _
  have h₁ := Extends.trans hj₁ hpur.opensRange
  rw [hbk] at h₁
  have h₂ := Extends.trans hV h₁
  rw [reassoc_of% hl] at h₂
  obtain ⟨Y, qY, _, _, jY, hY⟩ := h₂
  exact ⟨_, pullback.snd qY m, inferInstance, inferInstance, _, isPullback_lift hY⟩

end

end SectionConjecture.Standard.CoverSpecialization
