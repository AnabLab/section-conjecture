import SectionConjecture.Standard.PointHilbert.FrameCover
import SectionConjecture.Standard.PointHilbert.Spread

/-!
# The Hilbert scheme of points

Let `𝒳` be a separated finite-type scheme over `Spec R` with finitely many affine opens such that
every set of at most `g` points of a fibre lies in one of them. Then the finite flat families of
closed subschemes of `𝒳` of degree `g` are represented by a scheme of finite type over `R`
(`PointHilbert.exists_hilbert`).
-/

noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open SectionConjecture.RelPic (changeParam changeParam_fst changeParam_snd)

namespace SectionConjecture.PointHilbert

/-- An algebra of dimension `g` over a field has at most `g` prime ideals. -/
lemma card_le_finrank {K C : Type} [Field K] [CommRing C] [Algebra K C] [Module.Finite K C]
    (s : Finset (PrimeSpectrum C)) : s.card ≤ Module.finrank K C := by
  classical
  have : IsArtinianRing C := IsArtinianRing.of_finite K C
  have hc : Pairwise (Function.onFun IsCoprime fun p : s ↦ p.1.asIdeal) := fun p q hpq ↦ by
    have hp : p.1.asIdeal.IsMaximal :=
      have := p.1.isPrime; Ideal.IsPrime.isMaximal' inferInstance
    have hq : q.1.asIdeal.IsMaximal :=
      have := q.1.isPrime; Ideal.IsPrime.isMaximal' inferInstance
    exact Ideal.isCoprime_of_isMaximal fun h ↦ hpq (Subtype.ext (PrimeSpectrum.ext h))
  let f : C →ₗ[K] ∀ p : s, C ⧸ p.1.asIdeal :=
    LinearMap.pi fun p ↦ (Ideal.Quotient.mkₐ K p.1.asIdeal).toLinearMap
  have hf : Function.Surjective f := fun x ↦ by
    obtain ⟨c, hc⟩ := Ideal.pi_quotient_surjective hc x
    exact ⟨c, funext hc⟩
  have h (p : s) : 1 ≤ Module.finrank K (C ⧸ p.1.asIdeal) := by
    have : Nontrivial (C ⧸ p.1.asIdeal) := Ideal.Quotient.nontrivial_iff.mpr p.1.isPrime.ne_top
    exact Module.finrank_pos
  calc s.card = ∑ _p : s, 1 := by simp
    _ ≤ ∑ p : s, Module.finrank K (C ⧸ p.1.asIdeal) := Finset.sum_le_sum fun p _ ↦ h p
    _ = Module.finrank K (∀ p : s, C ⧸ p.1.asIdeal) := (Module.finrank_pi_fintype K).symm
    _ ≤ Module.finrank K C := LinearMap.finrank_le_finrank_of_surjective hf

/-- A ring map that gives a closed immersion of spectra is surjective. -/
lemma surjective_of_isClosedImmersion {D C : Type} [CommRing D] [CommRing C] (d : D →+* C)
    [IsClosedImmersion (Spec.map (CommRingCat.ofHom d))] : Function.Surjective d := by
  have h := (IsClosedImmersion.isAffine_surjective_of_isAffine (Spec.map (CommRingCat.ofHom d))).2
  intro c
  obtain ⟨x, hx⟩ := h ((Scheme.ΓSpecIso (.of C)).inv c)
  refine ⟨(Scheme.ΓSpecIso (.of D)).hom x, ?_⟩
  refine (ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom d)) x).symm.trans
    ((congrArg (Scheme.ΓSpecIso (.of C)).hom hx).trans ?_)
  exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of C)).inv_hom_id c

variable {R : Type} [CommRing R] {𝒳 : SFT (Spec (.of R))} {U : AffOpen 𝒳} {g : ℕ} {b : Fin g → U.A}

/-- If `Spec C → 𝒳 ×_R Spec B` is a closed immersion, then `A ⊗ B → C` is surjective. -/
lemma span_eq_top_of_closed {B C : Type} [CommRing B] [CommRing C] [Algebra R B] [Algebra B C]
    (α : U.A →+* C) (h) [IsClosedImmersion (frameMap U B α h)] :
    Submodule.span B (Set.range α) = ⊤ := by
  let D := TensorProduct R U.A B
  let : Algebra R C := ((algebraMap B C).comp (algebraMap R B)).toAlgebra
  have : IsScalarTower R B C := .of_algebraMap_eq fun _ ↦ rfl
  let α' : U.A →ₐ[R] C := { α with commutes' := h }
  let d : D →ₐ[R] C := Algebra.TensorProduct.lift α' (IsScalarTower.toAlgHom R B C)
    fun _ _ ↦ Commute.all _ _
  have hd (a : U.A) (x : B) : d (a ⊗ₜ x) = α a * algebraMap B C x :=
    Algebra.TensorProduct.lift_tmul _ _ _ _ _
  let m : Spec (.of D) ⟶ pullback 𝒳.π (sp R B).hom :=
    pullback.lift (Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) ≫ U.u)
      (Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight (R := R) (A := U.A) (B := B)).toRingHom)) (by
        rw [Category.assoc, U.comp_π]
        exact (isPullback_SpecMap_of_isPushout _ _ _ _
          (CommRingCat.isPushout_tensorProduct R U.A B)).w)
  have hm : Spec.map (CommRingCat.ofHom d.toRingHom) ≫ m = frameMap U B α h := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, frameMap_fst, ← Category.assoc, ← Spec.map_comp,
        ← CommRingCat.ofHom_comp]
      congr 3
      ext a
      exact (hd a 1).trans (by rw [map_one, mul_one])
    · rw [Category.assoc, pullback.lift_snd, frameMap_snd, ← Spec.map_comp,
        ← CommRingCat.ofHom_comp]
      congr 2
      ext x
      exact (hd 1 x).trans (by rw [map_one, one_mul])
  have : IsSeparated m := inferInstance
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom d.toRingHom)) := by
    have : IsClosedImmersion (Spec.map (CommRingCat.ofHom d.toRingHom) ≫ m) := hm ▸ ‹_›
    exact IsClosedImmersion.of_comp _ m
  have hs := surjective_of_isClosedImmersion d.toRingHom
  rw [eq_top_iff]
  rintro c -
  obtain ⟨x, rfl⟩ := hs c
  change d x ∈ _
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => exact map_add d x y ▸ Submodule.add_mem _ hx hy
  | tmul a x =>
    rw [hd, mul_comm, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

/-- A family over a field has at most `g` points. -/
lemma ncard_points_le {K : Type} [Field K] [Algebra R K] (y : Fam 𝒳 g (sp R K)) :
    (Set.range (y.1.subschemeι ≫ pullback.fst _ _)).Finite ∧
      (Set.range (y.1.subschemeι ≫ pullback.fst _ _)).ncard ≤ g := by
  classical
  let Z := y.1.subscheme
  let p : Z ⟶ Spec (.of K) := y.1.subschemeι ≫ pullback.snd 𝒳.π (sp R K).hom
  have hfin : IsFinite p := y.2.finite
  have hflat : Flat p := y.2.flat
  have : IsAffine Z := isAffine_of_isAffineHom p
  let C := Γ(Z, ⊤)
  obtain ⟨β, hβ⟩ := Spec.map_surjective (Z.isoSpec.inv ≫ p : Spec C ⟶ Spec (.of K))
  let : Algebra K C := β.hom.toAlgebra
  have : Module.Finite K C := by
    have : IsFinite (Spec.map β) := by rw [hβ]; infer_instance
    rw [IsFinite.SpecMap_iff] at this
    exact this
  have hr : Module.finrank K C = g := by
    let t : Spec (.of K) := IsLocalRing.closedPoint K
    have h1 : (Spec.map β).finrank t = g := by
      rw [hβ, Scheme.Hom.finrank_comp_left_of_isIso]
      exact y.2.rank t
    have h2 := Scheme.Hom.finrank_SpecMap_algebraMap K C t
    rw [Module.rankAtStalk_eq_finrank_of_free] at h2
    exact h2.symm.trans h1
  have hfinZ : Finite Z := by
    have : IsArtinianRing C := IsArtinianRing.of_finite K C
    have : Finite (PrimeSpectrum C) := inferInstance
    exact Finite.of_injective Z.isoSpec.hom Z.isoSpec.hom.homeomorph.injective
  refine ⟨Set.finite_range _, ?_⟩
  have := Fintype.ofFinite Z
  have : Fintype (PrimeSpectrum C) := Fintype.ofInjective
    (Z.isoSpec.inv : Spec C → Z) Z.isoSpec.inv.homeomorph.injective
  calc _ ≤ Nat.card Z := by
        rw [← Set.image_univ, ← Set.ncard_univ]
        exact Set.ncard_image_le Set.finite_univ
    _ = Nat.card (PrimeSpectrum C) := Nat.card_congr Z.isoSpec.hom.homeomorph.toEquiv
    _ ≤ g := by
        rw [Nat.card_eq_fintype_card, ← hr]
        exact card_le_finrank Finset.univ

variable (g) in
/-- Finitely many affine opens such that every set of at most `g` points of a fibre lies in one of
them. -/
structure Covers {ι : Type} (U : ι → AffOpen 𝒳) : Prop where
  finite : Finite ι
  finiteType (i : ι) : Algebra.FiniteType R (U i).A
  exists_subset (F : Set 𝒳.X) (s : Spec (.of R)) : F.Finite → F.ncard ≤ g → (∀ x ∈ F, 𝒳.π x = s) →
    ∃ i, F ⊆ Set.range (U i).u

/-- The finite set of frames that is used on each member of the cover. -/
def Covers.frames {ι : Type} {U : ι → AffOpen 𝒳} (hU : Covers g U) (i : ι) : Set (U i).A :=
  have := hU.finiteType i
  (exists_finite_basis R (U i).A g).choose

lemma Covers.finite_frames {ι : Type} {U : ι → AffOpen 𝒳} (hU : Covers g U) (i : ι) :
    (hU.frames i).Finite :=
  have := hU.finiteType i
  (exists_finite_basis R (U i).A g).choose_spec.1

/-- A family over a field comes from a frame of the finite set. -/
lemma Covers.exists_isFrame {ι : Type} {U : ι → AffOpen 𝒳} (hU : Covers g U) {K : Type} [Field K]
    [Algebra R K] (y : Fam 𝒳 g (sp R K)) :
    ∃ (i : ι) (b : Fin g → (U i).A) (D : Type) (_ : CommRing D) (_ : Algebra K D)
      (α : (U i).A →+* D) (h : IsFrame (R := R) (B := K) b α), (∀ k, b k ∈ hU.frames i) ∧
        y = h.isFam.toFam := by
  obtain ⟨i, hi⟩ := hU.exists_subset _ ((sp R K).hom (IsLocalRing.closedPoint K))
    (ncard_points_le y).1 (ncard_points_le y).2 (by
      rintro _ ⟨z, rfl⟩
      rw [← Scheme.Hom.comp_apply, Category.assoc, pullback.condition, ← Category.assoc,
        Scheme.Hom.comp_apply]
      exact congrArg _ (Subsingleton.elim (α := PrimeSpectrum K) _ _))
  obtain ⟨C, _, _, α, h, hf, rfl⟩ := exists_frameMap y hi
  have := hU.finiteType i
  have := hf.closed
  have hs := frameMap_snd (𝒳 := 𝒳) α h
  have : Module.Finite K C := by
    have := hf.finite
    rw [hs, IsFinite.SpecMap_iff] at this
    exact RingHom.finite_algebraMap.mp this
  have hr : Module.finrank K C = g := by
    let t : Spec (.of K) := IsLocalRing.closedPoint K
    have h1 := hf.rank t
    rw [hs] at h1
    refine Eq.trans ?_ ((Scheme.Hom.finrank_SpecMap_algebraMap K C t).symm.trans h1)
    rw [Module.rankAtStalk_eq_finrank_of_free]
    rfl
  obtain ⟨b, e, hb, he⟩ := (exists_finite_basis R (U i).A g).choose_spec.2 α h
    (span_eq_top_of_closed α h) hr
  exact ⟨i, b, C, _, _, α, ⟨h, e, he⟩, hb, rfl⟩

/-- **The Hilbert scheme of points.** -/
theorem exists_hilbert {ι : Type} {U : ι → AffOpen 𝒳} (hU : Covers g U) :
    ∃ (H : Over (Spec (.of R))) (v : Fam 𝒳 g H), LocallyOfFiniteType H.hom ∧
      QuasiCompact H.hom ∧ ∀ {T : Over (Spec (.of R))} (y : Fam 𝒳 g T), ∃! f : T ⟶ H,
        v.pull f = y := by
  let J := Σ i, (Fin g → hU.frames i)
  let bJ (j : J) : Fin g → (U j.1).A := fun k ↦ (j.2 k).1
  have : Finite J := by
    have := hU.finite
    have (i : ι) : Finite (hU.frames i) := (hU.finite_frames i).to_subtype
    infer_instance
  obtain ⟨H, v, huniv, j, hj, hjc⟩ := OverGluing.exists_universal (F := famFunctor 𝒳 g)
    (glues 𝒳 g) (fun j : J ↦ sp R (ChartAlgebra.Q R (bJ j))) (fun j ↦ family (U j.1) (bJ j))
    (fun j ↦ isChart_family _ _) (by
      intro T y t
      let K := T.left.residueField t
      let i : Spec K ⟶ T.left := T.left.fromSpecResidueField t
      obtain ⟨_, hK⟩ := exists_eq_sp (i ≫ T.hom)
      let a : Over.mk (i ≫ T.hom) ⟶ T := Over.homMk i rfl
      obtain ⟨x, hx⟩ : ∃ x, a.left x = t := ⟨IsLocalRing.closedPoint K,
        T.left.fromSpecResidueField_apply t _⟩
      revert x
      generalize a = a
      revert a
      rw [hK]
      intro a x hx
      obtain ⟨i, b, D, _, _, α, h, hb, e⟩ := hU.exists_isFrame (Fam.pull a y)
      obtain ⟨V, φ, hV, hφ⟩ := exists_pull_family_nhds y h a e x
      exact ⟨⟨i, fun k ↦ ⟨b k, hb k⟩⟩, V, φ, hx ▸ hV, hφ⟩)
  let 𝒰 : H.left.OpenCover := Scheme.Cover.mkOfCovers J
    (fun k ↦ Spec (.of (ChartAlgebra.Q R (bJ k)))) (fun k ↦ (j k).left)
    (fun h ↦ (hjc h).imp fun k ⟨x, hx⟩ ↦ ⟨x, hx⟩) hj
  refine ⟨H, v, ?_, ?_, fun y ↦ huniv y⟩
  · have : IsZariskiLocalAtSource @LocallyOfFiniteType :=
      HasRingHomProperty.instIsZariskiLocalAtSource
    refine (IsZariskiLocalAtSource.iff_of_openCover (P := @LocallyOfFiniteType) 𝒰).mpr fun k ↦ ?_
    change LocallyOfFiniteType ((j k).left ≫ H.hom)
    rw [Over.w]
    have := hU.finiteType k.1
    exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
      (RingHom.finiteType_algebraMap.mpr inferInstance)
  · have : CompactSpace H.left := by
      rw [← isCompact_univ_iff]
      have : (Set.univ : Set H.left) = ⋃ k : J, Set.range (j k).left :=
        (Set.eq_univ_of_forall fun h ↦ Set.mem_iUnion.mpr (hjc h)).symm
      rw [this]
      exact isCompact_iUnion fun k ↦
        isCompact_range (X := Spec (.of (ChartAlgebra.Q R (bJ k)))) (j k).left.continuous
    exact quasiCompact_of_compactSpace H.hom

end SectionConjecture.PointHilbert
