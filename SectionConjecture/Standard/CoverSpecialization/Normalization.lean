import SectionConjecture.Standard.CoverSpecialization.IntegralClosure
import SectionConjecture.Standard.CoverSpecialization.TorsorDescent
import Mathlib.AlgebraicGeometry.Normalization

/-!
# Extending a torsor to the generic points of the special fibre

Let `W` be a valuation ring of an algebraically closed field `K`, `X` a smooth `W`-scheme and `P` a
torsor over `X_K` under a finite group `G` of order invertible in `W`. The normalization of `X` in
`P` is finite étale around the points `ξ` of `X` where every function is a constant times a unit.
-/

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace

namespace SectionConjecture.Standard.CoverSpecialization

/-- The algebra of functions on an open subset of a scheme over `Spec W`. -/
noncomputable def constants {W : Type} [CommRing W] {X : Scheme.{0}} (p : X ⟶ Spec (.of W))
    (O : X.Opens) : CommRingCat.of W ⟶ Γ(X, O) :=
  (Scheme.ΓSpecIso (.of W)).inv ≫ p.appLE ⊤ O le_top

theorem isPushout_constants {W K : Type} [CommRing W] [CommRing K] (φ : W →+* K)
    {X X' : Scheme.{0}} {p : X ⟶ Spec (.of W)} {b : X' ⟶ X} {p' : X' ⟶ Spec (.of K)}
    (hb : IsPullback b p' p (Spec.map (CommRingCat.ofHom φ))) {O : X.Opens}
    (hO : IsAffineOpen O) :
    IsPushout (constants p O) (CommRingCat.ofHom φ) (b.app O) (constants p' (b ⁻¹ᵁ O)) := by
  have h := (isIso_pushoutSection_iff hb (US := ⊤) (UT := ⊤) (UX := O) (UY := b ⁻¹ᵁ O) le_top
    le_top (by simp)).mp (isIso_pushoutSection_of_isAffineOpen hb _ _ _ (isAffineOpen_top _)
      (isAffineOpen_top _) hO)
  refine h.of_iso (Scheme.ΓSpecIso _) (Iso.refl _) (Scheme.ΓSpecIso _) (Iso.refl _) ?_ ?_ ?_ ?_
  · simp [constants]
  · refine (congrArg (· ≫ _) (Scheme.Hom.appLE_eq_app _)).trans ?_
    exact Scheme.ΓSpecIso_naturality _
  · simp [Scheme.Hom.app_eq_appLE]
  · simp [constants]

/-- Functions on affine open subsets inject along flat surjections. -/
theorem app_injective {X Y : Scheme.{0}} (r : X ⟶ Y) [Flat r] [Surjective r] [IsAffineHom r]
    {V : Y.Opens} (hV : IsAffineOpen V) : Function.Injective (r.app V) := by
  have : IsAffine V := hV
  have : IsAffine (r ⁻¹ᵁ V) := hV.preimage r
  have hs : Surjective (r ∣_ V) := MorphismProperty.of_isPullback (P := @Surjective)
    (isPullback_morphismRestrict r V).flip inferInstance
  have hflat : (r ∣_ V).appTop.hom.FaithfullyFlat := by
    rw [RingHom.FaithfullyFlat.iff_flat_and_comap_surjective]
    refine ⟨Scheme.Hom.flat_appTop _, ?_⟩
    have : Surjective (Spec.map (r ∣_ V).appTop) := by
      have h : Spec.map (r ∣_ V).appTop =
          (r ⁻¹ᵁ V).toScheme.isoSpec.inv ≫ r ∣_ V ≫ V.toScheme.isoSpec.hom := by
        rw [Iso.eq_inv_comp]
        exact Scheme.isoSpec_hom_naturality _
      rw [h]
      infer_instance
    exact this.surj
  have hinj : Function.Injective (r ∣_ V).appTop := hflat.injective
  have h : r.app V = V.topIso.inv ≫ (r ∣_ V).appTop ≫ (r ⁻¹ᵁ V).topIso.hom := by
    rw [← topIso_hom_app, Iso.inv_hom_id_assoc]
  rw [h]
  exact ((r ⁻¹ᵁ V).topIso.commRingCatIsoToRingEquiv.injective.comp hinj).comp
    V.topIso.symm.commRingCatIsoToRingEquiv.injective

/-- The action on functions is linear over the functions on the base. -/
theorem smulCommClass_sectionAction {P X : Scheme.{0}} {G : Type} [Group G] {a : G → (P ⟶ P)}
    (h : P ⟶ X) (ha : ∀ g, a g ≫ h = h) (ha₁ : a 1 = 𝟙 P)
    (ha₂ : ∀ g h, a (g * h) = a h ≫ a g) (O : X.Opens) :
    letI := (h.app O).hom.toAlgebra
    letI := sectionAction h ha ha₁ ha₂ O
    SMulCommClass G Γ(X, O) Γ(P, h ⁻¹ᵁ O) := by
  let _ := (h.app O).hom.toAlgebra
  let _ := sectionAction h ha ha₁ ha₂ O
  refine ⟨fun g c x ↦ ?_⟩
  rw [Algebra.smul_def, Algebra.smul_def, smul_mul']
  congr 1
  have hO : h ⁻¹ᵁ O ≤ a g⁻¹ ⁻¹ᵁ h ⁻¹ᵁ O := by rw [← Scheme.Hom.comp_preimage, ha]
  change (h.app O ≫ (a g⁻¹).appLE _ _ hO) c = h.app O c
  congr 2
  rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
  simp only [ha]

theorem notMem_primeIdealOf_iff {X : Scheme.{0}} {O : X.Opens} (hO : IsAffineOpen O) (ξ : O)
    (s : Γ(X, O)) : s ∉ (hO.primeIdealOf ξ).asIdeal ↔ ξ.1 ∈ X.basicOpen s := by
  have h := hO.fromSpec_preimage_basicOpen s
  have h' : hO.primeIdealOf ξ ∈ hO.fromSpec ⁻¹ᵁ X.basicOpen s ↔ ξ.1 ∈ X.basicOpen s := by
    rw [← hO.fromSpec_primeIdealOf ξ]
    rfl
  rw [← h', h]
  rfl

section

variable {W K : Type} [CommRing W] [IsDomain W] [ValuationRing W] [Field K] [IsAlgClosed K]
  [Algebra W K] [IsFractionRing W K] {X XK P : Scheme.{0}} {p : X ⟶ Spec (.of W)} {b : XK ⟶ X}
  {pK : XK ⟶ Spec (.of K)} (hb : IsPullback b pK p (Spec.map (CommRingCat.ofHom (algebraMap W K))))
  {r : P ⟶ XK} [IsFinite r] [Etale r] [Surjective r] {G : Type} [Group G] [Finite G]
  {a : G → (P ⟶ P)} (ht : IsTorsorAction r a)

include hb ht

omit [IsFinite r] [Etale r] [Surjective r] [Finite G] [IsDomain W] [ValuationRing W]
  [IsAlgClosed K] [IsFractionRing W K] hb in
theorem comp_comp (g : G) : a g ≫ r ≫ b = r ≫ b := by rw [reassoc_of% ht.comp g]

/-- `G` acts freely on the integral closure around `ξ`. -/
theorem exists_forall_mem_span [Smooth p] (hG : IsUnit (Nat.card G : W)) {O : X.Opens}
    (hO : IsAffineOpen O) (ξ : O)
    (hval : ∀ c : Γ(X, O), (∀ s, ξ.1 ∈ X.basicOpen s → s * c ≠ 0) →
      ∃ s, ξ.1 ∈ X.basicOpen s ∧ ∃ t, ξ.1 ∈ X.basicOpen t ∧ ∃ w : W, s * c = t * constants p O w) :
    letI := ((r ≫ b).app O).hom.toAlgebra
    letI := sectionAction (r ≫ b) (comp_comp ht) ht.map_one ht.map_mul O
    haveI := smulCommClass_sectionAction (r ≫ b) (comp_comp ht) ht.map_one ht.map_mul O
    ∃ s, ξ.1 ∈ X.basicOpen s ∧ ∀ σ : G, σ ≠ 1 →
      algebraMap Γ(X, O) (integralClosure Γ(X, O) Γ(P, (r ≫ b) ⁻¹ᵁ O)) s ∈
      Ideal.span (Set.range fun x : integralClosure Γ(X, O) Γ(P, (r ≫ b) ⁻¹ᵁ O) ↦ σ • x - x) := by
  let _ : Algebra Γ(X, O) Γ(P, (r ≫ b) ⁻¹ᵁ O) := ((r ≫ b).app O).hom.toAlgebra
  let _ := sectionAction (r ≫ b) (comp_comp ht) ht.map_one ht.map_mul O
  have := smulCommClass_sectionAction (r ≫ b) (comp_comp ht) ht.map_one ht.map_mul O
  let B : Type := Γ(XK, b ⁻¹ᵁ O)
  let _ : Algebra W Γ(X, O) := (constants p O).hom.toAlgebra
  let _ : Algebra K B := (constants pK (b ⁻¹ᵁ O)).hom.toAlgebra
  let _ : Algebra Γ(X, O) B := (b.app O).hom.toAlgebra
  let _ : Algebra W B := ((constants pK (b ⁻¹ᵁ O)).hom.comp (algebraMap W K)).toAlgebra
  let _ : Algebra B Γ(P, (r ≫ b) ⁻¹ᵁ O) := (r.app (b ⁻¹ᵁ O)).hom.toAlgebra
  have hpo := isPushout_constants _ hb hO
  have : IsScalarTower W Γ(X, O) B := .of_algebraMap_eq' (congrArg CommRingCat.Hom.hom hpo.w).symm
  have : IsScalarTower W K B := .of_algebraMap_eq' rfl
  have : IsScalarTower Γ(X, O) B Γ(P, (r ≫ b) ⁻¹ᵁ O) :=
    .of_algebraMap_eq' (congrArg CommRingCat.Hom.hom (Scheme.Hom.comp_app r b O))
  have : Algebra.IsPushout W Γ(X, O) K B := CommRingCat.isPushout_iff_isPushout.mp hpo
  have hsm : (constants p O).hom.Smooth := by
    have h₁ : (p.appLE ⊤ O le_top).hom.Smooth := p.smooth_appLE (isAffineOpen_top _) hO le_top
    exact RingHom.Smooth.respectsIso.2 _ (Scheme.ΓSpecIso (.of W)).symm.commRingCatIsoToRingEquiv h₁
  have : Algebra.Smooth W Γ(X, O) := hsm
  have : SMulCommClass G B Γ(P, (r ≫ b) ⁻¹ᵁ O) :=
    smulCommClass_sectionAction r ht.comp ht.map_one ht.map_mul (b ⁻¹ᵁ O)
  have : IsAffineHom b := MorphismProperty.of_isPullback (P := @IsAffineHom) hb.flip inferInstance
  have hbO : IsAffineOpen (b ⁻¹ᵁ O) := hO.preimage b
  have : Algebra.IsIntegral B Γ(P, (r ≫ b) ⁻¹ᵁ O) :=
    algebraMap_isIntegral_iff.mp (r.isIntegral_app _ hbO)
  have hBE : Function.Injective (algebraMap B Γ(P, (r ≫ b) ⁻¹ᵁ O)) := app_injective r hbO
  have hfree (σ : G) (hσ : σ ≠ 1) :
      Ideal.span (Set.range fun x : Γ(P, (r ≫ b) ⁻¹ᵁ O) ↦ σ • x - x) = ⊤ :=
    ht.span_eq_top (hbO.preimage r) σ⁻¹ (inv_ne_one.mpr hσ) _
  have hξ (s : Γ(X, O)) : s ∉ (hO.primeIdealOf ξ).asIdeal ↔ ξ.1 ∈ X.basicOpen s :=
    notMem_primeIdealOf_iff hO ξ s
  obtain ⟨s, hs, h⟩ := exists_notMem_forall_mem_span (W := W) (K := K) (B := B) (G := G) hBE hG hfree
    (hO.primeIdealOf ξ).asIdeal fun c hc ↦ by
      obtain ⟨s, hs, t, ht, w, hw⟩ := hval c fun s hs ↦ hc s ((hξ s).mpr hs)
      exact ⟨s, (hξ s).mpr hs, t, (hξ t).mpr ht, w, hw⟩
  exact ⟨s, (hξ s).mp hs, h⟩

omit [IsAlgClosed K] in
/-- The normalization is étale over the affine open subsets where `G` acts freely. -/
theorem etale_fromNormalization [Smooth p] [QuasiCompact (r ≫ b)] [QuasiSeparated (r ≫ b)]
    {O : X.Opens} (hO : IsAffineOpen O)
    (hfree : letI := ((r ≫ b).app O).hom.toAlgebra
      letI := sectionAction (r ≫ b) (comp_comp ht) ht.map_one ht.map_mul O
      haveI := smulCommClass_sectionAction (r ≫ b) (comp_comp ht) ht.map_one ht.map_mul O
    haveI := smulCommClass_sectionAction (r ≫ b) (comp_comp ht) ht.map_one ht.map_mul O
      ∀ σ : G, σ ≠ 1 →
        Ideal.span (Set.range fun x : integralClosure Γ(X, O) Γ(P, (r ≫ b) ⁻¹ᵁ O) ↦ σ • x - x) = ⊤) :
    Etale ((r ≫ b).fromNormalization ∣_ O) := by
  let _ : Algebra Γ(X, O) Γ(P, (r ≫ b) ⁻¹ᵁ O) := ((r ≫ b).app O).hom.toAlgebra
  let _ := sectionAction (r ≫ b) (comp_comp ht) ht.map_one ht.map_mul O
  have := smulCommClass_sectionAction (r ≫ b) (comp_comp ht) ht.map_one ht.map_mul O
  let B : Type := Γ(XK, b ⁻¹ᵁ O)
  let _ : Algebra W Γ(X, O) := (constants p O).hom.toAlgebra
  let _ : Algebra K B := (constants pK (b ⁻¹ᵁ O)).hom.toAlgebra
  let _ : Algebra Γ(X, O) B := (b.app O).hom.toAlgebra
  let _ : Algebra W B := ((constants pK (b ⁻¹ᵁ O)).hom.comp (algebraMap W K)).toAlgebra
  let _ : Algebra B Γ(P, (r ≫ b) ⁻¹ᵁ O) := (r.app (b ⁻¹ᵁ O)).hom.toAlgebra
  have hpo := isPushout_constants _ hb hO
  have : IsScalarTower W Γ(X, O) B := .of_algebraMap_eq' (congrArg CommRingCat.Hom.hom hpo.w).symm
  have : IsScalarTower W K B := .of_algebraMap_eq' rfl
  have : IsScalarTower Γ(X, O) B Γ(P, (r ≫ b) ⁻¹ᵁ O) :=
    .of_algebraMap_eq' (congrArg CommRingCat.Hom.hom (Scheme.Hom.comp_app r b O))
  have : Algebra.IsPushout W Γ(X, O) K B := CommRingCat.isPushout_iff_isPushout.mp hpo
  have hsm : (constants p O).hom.Smooth := by
    have h₁ : (p.appLE ⊤ O le_top).hom.Smooth := p.smooth_appLE (isAffineOpen_top _) hO le_top
    exact RingHom.Smooth.respectsIso.2 _ (Scheme.ΓSpecIso (.of W)).symm.commRingCatIsoToRingEquiv h₁
  have : Algebra.Smooth W Γ(X, O) := hsm
  have : SMulCommClass G B Γ(P, (r ≫ b) ⁻¹ᵁ O) :=
    smulCommClass_sectionAction r ht.comp ht.map_one ht.map_mul (b ⁻¹ᵁ O)
  have : IsAffineHom b := MorphismProperty.of_isPullback (P := @IsAffineHom) hb.flip inferInstance
  have hbO : IsAffineOpen (b ⁻¹ᵁ O) := hO.preimage b
  have : Algebra.IsIntegral B Γ(P, (r ≫ b) ⁻¹ᵁ O) :=
    algebraMap_isIntegral_iff.mp (r.isIntegral_app _ hbO)
  have hBE : Function.Injective (algebraMap B Γ(P, (r ≫ b) ⁻¹ᵁ O)) := app_injective r hbO
  have hinv (x : Γ(P, (r ≫ b) ⁻¹ᵁ O)) (hx : ∀ g : G, g • x = x) :
      x ∈ (algebraMap B Γ(P, (r ≫ b) ⁻¹ᵁ O)).range := by
    refine ht.exists_app_eq hbO x fun g ↦ ?_
    have := hx g⁻¹
    change (a g⁻¹⁻¹).appLE _ _ _ x = x at this
    simp only [inv_inv] at this
    exact this
  obtain ⟨-, h₂⟩ := finite_and_etale_integralClosure (G := G) W K hBE hinv hfree
  let ν := (r ≫ b).fromNormalization
  have hf : ν.app O = CommRingCat.ofHom (algebraMap Γ(X, O)
      (integralClosure Γ(X, O) Γ(P, (r ≫ b) ⁻¹ᵁ O))) ≫ ((r ≫ b).normalizationObjIso hO).inv :=
    (r ≫ b).fromNormalization_app hO
  have hft : (ν ∣_ O).appTop = O.topIso.hom ≫ ν.app O ≫ (ν ⁻¹ᵁ O).topIso.inv := by
    rw [← Category.assoc, topIso_hom_app, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have : IsAffine O := hO
  have : IsAffine (ν ⁻¹ᵁ O) := hO.preimage ν
  let e := ((r ≫ b).normalizationObjIso hO).symm ≪≫ (ν ⁻¹ᵁ O).topIso.symm
  have hft' : (ν ∣_ O).appTop = O.topIso.hom ≫ CommRingCat.ofHom (algebraMap Γ(X, O)
      (integralClosure Γ(X, O) Γ(P, (r ≫ b) ⁻¹ᵁ O))) ≫ e.hom := by
    rw [hft, hf, Category.assoc]
    rfl
  rw [HasRingHomProperty.iff_of_isAffine (P := @Etale), hft']
  exact RingHom.Etale.respectsIso.2 _ O.topIso.commRingCatIsoToRingEquiv
    (RingHom.Etale.respectsIso.1 _ e.commRingCatIsoToRingEquiv
      (RingHom.etale_algebraMap.mpr h₂))

/-- The normalization is étale around `ξ`. -/
theorem exists_opens_etale [Smooth p] [QuasiCompact (r ≫ b)] [QuasiSeparated (r ≫ b)]
    (hG : IsUnit (Nat.card G : W)) {O : X.Opens} (hO : IsAffineOpen O) (ξ : O)
    (hval : ∀ c : Γ(X, O), (∀ s, ξ.1 ∈ X.basicOpen s → s * c ≠ 0) →
      ∃ s, ξ.1 ∈ X.basicOpen s ∧ ∃ t, ξ.1 ∈ X.basicOpen t ∧ ∃ w : W, s * c = t * constants p O w) :
    ∃ O' : X.Opens, IsAffineOpen O' ∧ ξ.1 ∈ O' ∧ Etale ((r ≫ b).fromNormalization ∣_ O') := by
  obtain ⟨s, hs, h⟩ := exists_forall_mem_span hb ht hG hO ξ hval
  refine ⟨X.basicOpen s, hO.basicOpen s, hs,
    etale_fromNormalization hb ht (hO.basicOpen s) fun σ hσ ↦ ?_⟩
  let _ : Algebra Γ(X, O) Γ(P, (r ≫ b) ⁻¹ᵁ O) := ((r ≫ b).app O).hom.toAlgebra
  let _ := sectionAction (r ≫ b) (comp_comp ht) ht.map_one ht.map_mul O
  have := smulCommClass_sectionAction (r ≫ b) (comp_comp ht) ht.map_one ht.map_mul O
  let _ : Algebra Γ(X, X.basicOpen s) Γ(P, (r ≫ b) ⁻¹ᵁ X.basicOpen s) :=
    ((r ≫ b).app (X.basicOpen s)).hom.toAlgebra
  let _ := sectionAction (r ≫ b) (comp_comp ht) ht.map_one ht.map_mul (X.basicOpen s)
  have := smulCommClass_sectionAction (r ≫ b) (comp_comp ht) ht.map_one ht.map_mul (X.basicOpen s)
  refine span_eq_top_of_map (X.presheaf.map (homOfLE (X.basicOpen_le s)).op).hom
    (P.presheaf.map (homOfLE ((r ≫ b).preimage_mono (X.basicOpen_le s))).op).hom (fun c ↦ ?_)
    (fun g x ↦ ?_) ?_ (h σ hσ)
  · exact (congrArg (fun f ↦ f.hom c) ((r ≫ b).naturality (homOfLE (X.basicOpen_le s)).op)).symm
  · have h₁ (O : X.Opens) : (r ≫ b) ⁻¹ᵁ O ≤ a g⁻¹ ⁻¹ᵁ (r ≫ b) ⁻¹ᵁ O := by
      rw [← Scheme.Hom.comp_preimage, comp_comp ht]
    change ((a g⁻¹).appLE _ _ (h₁ O) ≫ P.presheaf.map _) x =
      (P.presheaf.map _ ≫ (a g⁻¹).appLE _ _ (h₁ (X.basicOpen s))) x
    rw [Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]
  · exact RingedSpace.isUnit_res_basicOpen _ s

omit hb ht [Etale r] [Surjective r] [IsDomain W] [ValuationRing W] [IsAlgClosed K]
  [IsFractionRing W K] in
/-- An integral cover of an open subscheme is recovered from its normalization. -/
theorem isPullback_toNormalization [IsOpenImmersion b] [QuasiCompact (r ≫ b)]
    [QuasiSeparated (r ≫ b)] :
    IsPullback (r ≫ b).toNormalization r (r ≫ b).fromNormalization b := by
  have h₁ : IsPullback (𝟙 P) r (r ≫ b) b := .of_horiz_isIso_mono ⟨by simp⟩
  let e := h₁.isoPullback
  have he : e.hom ≫ pullback.snd (r ≫ b) b = r := h₁.isoPullback_hom_snd
  have he' : e.hom ≫ pullback.fst (r ≫ b) b = 𝟙 P := h₁.isoPullback_hom_fst
  have : IsIntegralHom (pullback.snd (r ≫ b) b) := by
    rw [show pullback.snd (r ≫ b) b = e.inv ≫ r from (Iso.eq_inv_comp e).mpr he]
    infer_instance
  refine IsPullback.of_iso_pullback ⟨by simp⟩
    (e ≪≫ asIso (pullback.snd (r ≫ b) b).toNormalization ≪≫
      asIso ((r ≫ b).normalizationPullback b)) ?_ ?_
  · simp only [Iso.trans_hom, asIso_hom, Category.assoc,
      Scheme.Hom.toNormalization_normalizationPullback_fst]
    rw [reassoc_of% he']
  · simp only [Iso.trans_hom, asIso_hom, Category.assoc, Scheme.Hom.normalizationPullback_snd,
      Scheme.Hom.toNormalization_fromNormalization]
    exact he

omit hb ht [IsFinite r] [Etale r] [Surjective r] [IsDomain W] [ValuationRing W] [IsAlgClosed K]
  [IsFractionRing W K] in
theorem morphismRestrict_of_iSup {Y : Scheme.{0}} (ν : Y ⟶ X) (Q : MorphismProperty Scheme.{0})
    [IsZariskiLocalAtTarget Q] [Q.IsStableUnderBaseChange] (U : X.Opens)
    (h : ∀ x ∈ U, ∃ V : X.Opens, x ∈ V ∧ Q (ν ∣_ V)) : Q (ν ∣_ U) := by
  refine IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict fun x ↦ ?_
  obtain ⟨V, hxV, hV⟩ := h x.1 x.2
  let V' : (U : Scheme).Opens := U.ι ⁻¹ᵁ V
  refine ⟨V', hxV, ?_⟩
  have hl : Set.range (V'.ι ≫ U.ι) ⊆ Set.range V.ι := by
    rintro _ ⟨y, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact y.2
  have h₁ := (isPullback_morphismRestrict (ν ∣_ U) V').paste_vert (isPullback_morphismRestrict ν U)
  have h₂ := isPullback_morphismRestrict ν V
  have hl' := IsOpenImmersion.lift_fac V.ι (V'.ι ≫ U.ι) hl
  have hw : (ν ∣_ U) ∣_ V' ≫ IsOpenImmersion.lift V.ι _ hl ≫ V.ι =
      (((ν ∣_ U) ⁻¹ᵁ V').ι ≫ (ν ⁻¹ᵁ U).ι) ≫ ν := by
    rw [hl', h₁.w]
  refine MorphismProperty.of_isPullback (P := Q) (IsPullback.of_bot
    (v₁₁ := h₂.lift ((ν ∣_ U) ∣_ V' ≫ IsOpenImmersion.lift V.ι _ hl) _
      ((Category.assoc _ _ _).trans hw))
    (v₁₂ := IsOpenImmersion.lift V.ι _ hl) ?_ (h₂.lift_fst _ _ _).symm h₂).flip hV
  rwa [h₂.lift_snd, hl']

/-- **Extension to the generic points of the special fibre.** The torsor `P` extends to a finite
étale cover of a quasi-compact open subscheme which contains given points where every function is a
constant times a unit. -/
theorem exists_opens_extension [IsOpenImmersion b] [CompactSpace XK] [Smooth p]
    (hG : IsUnit (Nat.card G : W)) (T : Set X) (hT : T.Finite)
    (hval : ∀ ξ ∈ T, ∃ O : X.Opens, IsAffineOpen O ∧ ξ ∈ O ∧
      ∀ c : Γ(X, O), (∀ s, ξ ∈ X.basicOpen s → s * c ≠ 0) →
      ∃ s, ξ ∈ X.basicOpen s ∧ ∃ t, ξ ∈ X.basicOpen t ∧ ∃ w : W, s * c = t * constants p O w) :
    ∃ (U : X.Opens) (l : XK ⟶ U), IsCompact (U : Set X) ∧ T ⊆ U ∧ l ≫ U.ι = b ∧ Extends l r := by
  have : IsAffineHom b := MorphismProperty.of_isPullback (P := @IsAffineHom) hb.flip inferInstance
  have H (ξ : T) : ∃ O : X.Opens, IsAffineOpen O ∧ ξ.1 ∈ O ∧
      Etale ((r ≫ b).fromNormalization ∣_ O) := by
    obtain ⟨O, hO, hξ, h⟩ := hval ξ.1 ξ.2
    exact exists_opens_etale hb ht hG hO ⟨ξ.1, hξ⟩ h
  choose O hO hξ hν using H
  have : Finite T := hT
  let U : X.Opens := b.opensRange ⊔ ⨆ ξ, O ξ
  have hbU : Set.range b ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    exact fun x hx ↦ Opens.mem_sup.mpr (.inl hx)
  let l := IsOpenImmersion.lift U.ι b hbU
  have hl : l ≫ U.ι = b := IsOpenImmersion.lift_fac ..
  refine ⟨U, l, ?_, fun ξ hξT ↦ ?_, hl, ?_⟩
  · have h₁ : IsCompact (b.opensRange : Set X) := isCompact_range b.continuous
    have h₂ : IsCompact ((⨆ ξ, O ξ : X.Opens) : Set X) := by
      rw [Opens.coe_iSup]
      exact isCompact_iUnion fun ξ ↦ (hO ξ).isCompact
    exact h₁.union h₂
  · exact Opens.mem_sup.mpr (.inr (Opens.mem_iSup.mpr ⟨⟨ξ, hξT⟩, hξ _⟩))
  let ν := (r ≫ b).fromNormalization
  have hpb : IsPullback (r ≫ b).toNormalization r ν b := isPullback_toNormalization
  have hU : Etale (ν ∣_ U) := by
    have : IsZariskiLocalAtTarget (@Etale : MorphismProperty Scheme.{0}) :=
      HasRingHomProperty.instIsZariskiLocalAtTarget (Q := RingHom.Etale) _
    have : MorphismProperty.RespectsIso (@Etale : MorphismProperty Scheme.{0}) :=
      this.toRespects
    refine morphismRestrict_of_iSup ν (@Etale : MorphismProperty Scheme.{0}) U fun x hx ↦ ?_
    rcases Opens.mem_sup.mp hx with hx | hx
    · refine ⟨b.opensRange, hx, ?_⟩
      rw [MorphismProperty.arrow_mk_iso_iff (P := @Etale) (morphismRestrictOpensRange ν b)]
      rw [show pullback.snd ν b = hpb.isoPullback.inv ≫ r by rw [hpb.isoPullback_inv_snd]]
      infer_instance
    · obtain ⟨ξ, hx⟩ := Opens.mem_iSup.mp hx
      exact ⟨O ξ, hx, hν ξ⟩
  have : IsFinite (ν ∣_ U) :=
    (IsFinite.iff_isIntegralHom_and_locallyOfFiniteType _).mpr ⟨inferInstance, inferInstance⟩
  have h₂ := isPullback_morphismRestrict ν U
  have hw : (r ≫ l) ≫ U.ι = (r ≫ b).toNormalization ≫ ν := by
    rw [Category.assoc, hl, hpb.w]
  refine ⟨_, ν ∣_ U, this, hU, h₂.lift (r ≫ l) (r ≫ b).toNormalization hw, ?_⟩
  refine IsPullback.of_right (h₁₂ := (ν ⁻¹ᵁ U).ι) (h₂₂ := U.ι) (v₁₃ := ν) ?_ (h₂.lift_fst _ _ _)
    h₂.flip
  rwa [h₂.lift_snd, hl]

end

end SectionConjecture.Standard.CoverSpecialization
