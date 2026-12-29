import SectionConjecture.Standard.PointHilbert.Chart
import SectionConjecture.Standard.PointHilbert.FrameSpread

/-!
# The charts of the Hilbert functor of points are open

If the fibre of a family of finite subschemes over one point lies in a chart of
`PointHilbert.family`, then so does the family over a neighbourhood
(`PointHilbert.exists_pull_family_nhds`). So the charts are open subfunctors of the Hilbert functor
(`PointHilbert.isChart_family`).
-/

noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open SectionConjecture.RelPic (changeParam changeParam_fst changeParam_snd)

namespace SectionConjecture.PointHilbert

variable {R : Type} [CommRing R] {𝒳 : SFT (Spec (.of R))} {U : AffOpen 𝒳} {g : ℕ} {b : Fin g → U.A}

/-- A family over an affine base that lies in the affine open `U` is given by a map of rings. -/
lemma exists_frameMap {B : Type} [CommRing B] [Algebra R B] (y : Fam 𝒳 g (sp R B))
    (hy : Set.range (y.1.subschemeι ≫ pullback.fst _ _) ⊆ Set.range U.u) :
    ∃ (C : Type) (_ : CommRing C) (_ : Algebra B C) (α : U.A →+* C) (h : _)
      (hi : IsFam 𝒳 g (T := sp R B) (frameMap U B α h)), y = hi.toFam := by
  let Z := y.1.subscheme
  have : IsFinite (y.1.subschemeι ≫ pullback.snd 𝒳.π (sp R B).hom) := y.2.finite
  have : IsAffine (sp R B).left := inferInstanceAs (IsAffine (Spec (.of B)))
  have : IsAffine Z := isAffine_of_isAffineHom (y.1.subschemeι ≫ pullback.snd 𝒳.π (sp R B).hom)
  let C := Γ(Z, ⊤)
  let i : Spec C ⟶ pullback 𝒳.π (sp R B).hom := Z.isoSpec.inv ≫ y.1.subschemeι
  have hi : IsFam 𝒳 g i := y.2.of_iso Z.isoSpec.symm
  have hr : Set.range (i ≫ pullback.fst _ _) ⊆ Set.range U.u := by
    refine subset_trans ?_ hy
    rintro _ ⟨z, rfl⟩
    exact ⟨Z.isoSpec.inv z, by simp [i]⟩
  obtain ⟨α, hα⟩ := Spec.map_surjective (IsOpenImmersion.lift U.u (i ≫ pullback.fst _ _) hr)
  obtain ⟨β, hβ⟩ := Spec.map_surjective (i ≫ pullback.snd _ _ : Spec C ⟶ Spec (.of B))
  let : Algebra B C := β.hom.toAlgebra
  have h (r : R) : α.hom (algebraMap R U.A r) = algebraMap B C (algebraMap R B r) := by
    have : Spec.map α ≫ Spec.map (CommRingCat.ofHom (algebraMap R U.A)) =
        Spec.map β ≫ Spec.map (CommRingCat.ofHom (algebraMap R B)) := by
      rw [hα, hβ, ← U.comp_π, IsOpenImmersion.lift_fac_assoc, Category.assoc, Category.assoc,
        pullback.condition]
      rfl
    rw [← Spec.map_comp, ← Spec.map_comp] at this
    exact congrArg (fun k : CommRingCat.of R ⟶ C ↦ k.hom r) (Spec.map_injective this)
  have he : frameMap U B α.hom h = i := by
    refine pullback.hom_ext ?_ ?_
    · rw [frameMap_fst]
      exact (congrArg (· ≫ U.u) hα).trans (IsOpenImmersion.lift_fac _ _ _)
    · rw [frameMap_snd]
      exact hβ
  refine ⟨C, inferInstance, inferInstance, α.hom, h, he ▸ hi, Subtype.ext ?_⟩
  change y.1 = (frameMap U B α.hom h).ker
  rw [he, Scheme.Hom.ker_comp_of_isIso, Scheme.IdealSheafData.ker_subschemeι]

/-- The points of a pulled back family come from the family. -/
lemma exists_point_of_pull {S : Scheme.{0}} {𝒳 : SFT S} {T T' : Over S} (f : T' ⟶ T)
    (y : Fam 𝒳 g T) (z' : (y.pull f).1.subscheme) :
    ∃ z : y.1.subscheme, (y.1.subschemeι ≫ pullback.fst _ _) z =
        ((y.pull f).1.subschemeι ≫ pullback.fst _ _) z' ∧
      (y.1.subschemeι ≫ pullback.snd _ _) z =
        f.left (((y.pull f).1.subschemeι ≫ pullback.snd _ _) z') := by
  obtain ⟨k, sq⟩ := isPullback_comap (changeParam 𝒳 f) y.1
  have h1 : k ≫ y.1.subschemeι ≫ pullback.fst _ _ =
      (y.pull f).1.subschemeι ≫ pullback.fst _ _ := by
    rw [← changeParam_fst 𝒳 f, ← Category.assoc, ← Category.assoc, ← sq.w]
    rfl
  have h2 : k ≫ y.1.subschemeι ≫ pullback.snd _ _ =
      ((y.pull f).1.subschemeι ≫ pullback.snd _ _) ≫ f.left := by
    rw [Category.assoc, ← changeParam_snd 𝒳 f, ← Category.assoc, ← Category.assoc, ← sq.w]
    rfl
  refine ⟨k z', (Scheme.Hom.comp_apply _ _ _).symm.trans ?_,
    (Scheme.Hom.comp_apply _ _ _).symm.trans ?_⟩
  · exact congrArg (fun f : _ ⟶ 𝒳.X ↦ f z') h1
  · exact (congrArg (fun f : _ ⟶ T.left ↦ f z') h2).trans (Scheme.Hom.comp_apply _ _ _)

/-- The points of a family over the image of `T'` come from the pulled back family. -/
lemma exists_point_pull {S : Scheme.{0}} {𝒳 : SFT S} {T T' : Over S} (f : T' ⟶ T)
    (y : Fam 𝒳 g T) (z : y.1.subscheme) (t : T'.left)
    (h : (y.1.subschemeι ≫ pullback.snd _ _) z = f.left t) :
    ∃ z' : (y.pull f).1.subscheme, ((y.pull f).1.subschemeι ≫ pullback.fst _ _) z' =
      (y.1.subschemeι ≫ pullback.fst _ _) z := by
  obtain ⟨k, sq⟩ := isPullback_comap (changeParam 𝒳 f) y.1
  have h1 : k ≫ y.1.subschemeι ≫ pullback.fst _ _ =
      (y.pull f).1.subschemeι ≫ pullback.fst _ _ := by
    rw [← changeParam_fst 𝒳 f, ← Category.assoc, ← Category.assoc, ← sq.w]
    rfl
  obtain ⟨z', hz', -⟩ := Scheme.exists_preimage_of_isPullback (isPullback_total f sq) z t h
  refine ⟨z', ?_⟩
  exact (congrArg (fun f : _ ⟶ 𝒳.X ↦ f z') h1).symm.trans
    ((Scheme.Hom.comp_apply _ _ _).trans (congrArg _ hz'))

/-- A family that lies in `U` over a point is given by a map of rings over a neighbourhood. -/
lemma exists_frameMap_nhds {T : Over (Spec (.of R))} (y : Fam 𝒳 g T) (t : T.left)
    (hy : ∀ z : y.1.subscheme, (y.1.subschemeι ≫ pullback.snd _ _) z = t →
      (y.1.subschemeι ≫ pullback.fst _ _) z ∈ Set.range U.u) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra R B) (C : Type) (_ : CommRing C) (_ : Algebra B C)
      (α : U.A →+* C) (h : _) (hi : IsFam 𝒳 g (T := sp R B) (frameMap U B α h))
      (j : sp R B ⟶ T), IsOpenImmersion j.left ∧ t ∈ Set.range j.left ∧ y.pull j = hi.toFam := by
  let p := y.1.subschemeι ≫ pullback.snd 𝒳.π T.hom
  let q := y.1.subschemeι ≫ pullback.fst 𝒳.π T.hom
  have : IsFinite p := y.2.finite
  let F : Set T.left := p '' (q ⁻¹' Set.range U.u)ᶜ
  have hF : IsClosed F := p.isClosedMap _
    (U.u.isOpenEmbedding.isOpen_range.preimage q.continuous).isClosed_compl
  have htF : t ∈ Fᶜ := by
    rintro ⟨z, hz, rfl⟩
    exact hz (hy z rfl)
  obtain ⟨W, hW, htW, hWF⟩ := exists_isAffineOpen_mem_and_subset (U := ⟨Fᶜ, hF.isOpen_compl⟩) htF
  let j : Over.mk (hW.fromSpec ≫ T.hom) ⟶ T := Over.homMk hW.fromSpec rfl
  have hj : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion hW.fromSpec)
  have hr : Set.range j.left = W := hW.range_fromSpec
  obtain ⟨_, hB⟩ := exists_eq_sp (hW.fromSpec ≫ T.hom)
  have hz : Set.range ((y.pull j).1.subschemeι ≫ pullback.fst _ _) ⊆ Set.range U.u := by
    rintro _ ⟨z, rfl⟩
    obtain ⟨z', h1, h2⟩ := exists_point_of_pull j y z
    rw [← h1]
    by_contra h
    exact hWF (hr ▸ ⟨_, h2.symm⟩ : p z' ∈ (W : Set T.left)) ⟨z', h, rfl⟩
  have ht : t ∈ Set.range j.left := hr ▸ htW
  revert hj ht hz
  generalize j = j
  revert j
  rw [hB]
  intro j hj hz ht
  obtain ⟨C, _, _, α, h, hi, e⟩ := exists_frameMap (y.pull j) hz
  exact ⟨_, _, _, C, _, _, α, h, hi, j, hj, ht, e⟩

/-- A field-valued point that lies in an open subscheme `sp R B` factors through it. -/
lemma exists_spMap_lift {T : Over (Spec (.of R))} {B K : Type} [CommRing B] [Algebra R B] [Field K]
    [Algebra R K] (j : sp R B ⟶ T) [IsOpenImmersion j.left] (f : sp R K ⟶ T) (x : (sp R K).left)
    (h : f.left x ∈ Set.range j.left) : ∃ q : B →ₐ[R] K, spMap q ≫ j = f := by
  have hr : Set.range f.left ⊆ Set.range j.left := by
    rintro _ ⟨z, rfl⟩
    have : z = x := Subsingleton.elim (α := PrimeSpectrum K) z x
    rwa [this]
  let k : sp R K ⟶ sp R B := Over.homMk (IsOpenImmersion.lift j.left f.left hr) (by
    rw [← Over.w j, IsOpenImmersion.lift_fac_assoc, Over.w f])
  obtain ⟨q, hq⟩ := exists_spMap k
  exact ⟨q, hq ▸ Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)⟩

lemma pull_comp {S : Scheme.{0}} {𝒳 : SFT S} {T T' T'' : Over S} (f : T'' ⟶ T') (f' : T' ⟶ T)
    (y : Fam 𝒳 g T) : y.pull (f ≫ f') = (y.pull f').pull f :=
  OverGluing.map_comp_op (F := famFunctor 𝒳 g) f f' y

lemma range_toFam {B C : Type} [CommRing B] [CommRing C] [Algebra R B] [Algebra B C]
    {α : U.A →+* C} {h} (hi : IsFam 𝒳 g (T := sp R B) (frameMap U B α h)) :
    Set.range (hi.toFam.1.subschemeι ≫ pullback.fst _ _) ⊆ Set.range U.u := by
  have := hi.closed
  obtain ⟨e, he⟩ := exists_iso_of_ker_eq hi.toFam.1.subschemeι (frameMap U B α h)
    (Scheme.IdealSheafData.ker_subschemeι _)
  have : hi.toFam.1.subschemeι ≫ pullback.fst _ _ =
      (e.hom ≫ Spec.map (CommRingCat.ofHom α)) ≫ U.u := by
    rw [← he, Category.assoc, Category.assoc, frameMap_fst]
  rw [this]
  rintro _ ⟨z, rfl⟩
  exact ⟨_, (Scheme.Hom.comp_apply _ _ _).symm⟩

/-- The base change of a family over an affine base that lies in `U`. -/
lemma isFam_baseChange {B C B' : Type} [CommRing B] [CommRing C] [Algebra R B] [Algebra B C]
    [CommRing B'] [Algebra R B'] [Algebra B B'] [IsScalarTower R B B'] {α : U.A →+* C} {h}
    (hi : IsFam 𝒳 g (T := sp R B) (frameMap U B α h)) :
    ∃ (h' : _) (hi' : IsFam 𝒳 g (T := sp R B') (frameMap U B'
      ((Algebra.TensorProduct.includeRight (R := B) (A := B') (B := C)).toRingHom.comp α) h')),
      hi'.toFam = hi.toFam.pull (spMap (IsScalarTower.toAlgHom R B B')) := by
  have h' (r : R) : (Algebra.TensorProduct.includeRight (R := B) (A := B') (B := C)).toRingHom.comp
      α (algebraMap R U.A r) = algebraMap B' _ (algebraMap R B' r) := by
    change Algebra.TensorProduct.includeRight (α _) = _
    rw [h]
    refine (Algebra.TensorProduct.includeRight.commutes (algebraMap R B r)).trans ?_
    refine (Algebra.TensorProduct.algebraMap_apply _).trans ?_
    refine Eq.trans ?_ (Algebra.TensorProduct.algebraMap_apply _).symm
    exact congrArg (TensorProduct.tmul B · (1 : C)) (IsScalarTower.algebraMap_apply R B B' r).symm
  have sq := isPullback_frameMap α _ h h' (IsScalarTower.toAlgHom R B B')
    (Algebra.TensorProduct.includeRight (R := B) (A := B') (B := C)).toRingHom (fun _ ↦ rfl)
    (CommRingCat.isPushout_tensorProduct B B' C).flip
  exact ⟨h', hi.of_isPullback sq, (pull_toFam hi _ sq).symm⟩

/-- Pass from an open immersion to its image. -/
lemma exists_opens_of_isOpenImmersion {T W : Over (Spec (.of R))} (y : Fam 𝒳 g T)
    (j : W ⟶ T) [IsOpenImmersion j.left] (ψ : W ⟶ sp R (ChartAlgebra.Q R b))
    (h : (family U b).pull ψ = y.pull j) (w : W.left) :
    ∃ (V : T.left.Opens) (φ : OverGluing.res T V ⟶ sp R (ChartAlgebra.Q R b)),
      j.left w ∈ V ∧ (family U b).pull φ = y.pull (OverGluing.resι T V) := by
  let V := j.left.opensRange
  let k : OverGluing.res T V ⟶ W := Over.homMk
    (IsOpenImmersion.lift j.left V.ι (by rw [Scheme.Opens.range_ι]; rfl)) (by
      rw [← Over.w j, IsOpenImmersion.lift_fac_assoc]
      rfl)
  have hk : k ≫ j = OverGluing.resι T V :=
    Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)
  exact ⟨V, k ≫ ψ, ⟨w, rfl⟩, by rw [pull_comp, h, ← pull_comp, hk]⟩

/-- **Charts are open.** A family given by a frame over a field-valued point comes from the
universal family of the chart over a neighbourhood. -/
theorem exists_pull_family_nhds {T : Over (Spec (.of R))} (y : Fam 𝒳 g T) {K D : Type} [Field K]
    [CommRing D] [Algebra R K] [Algebra K D] {αK : U.A →+* D}
    (hK : IsFrame (R := R) (B := K) b αK) (f : sp R K ⟶ T) (hf : y.pull f = hK.isFam.toFam)
    (x : (sp R K).left) : ∃ (V : T.left.Opens) (φ : OverGluing.res T V ⟶ sp R (ChartAlgebra.Q R b)),
      f.left x ∈ V ∧ (family U b).pull φ = y.pull (OverGluing.resι T V) := by
  have hrf : Set.range ((y.pull f).1.subschemeι ≫ pullback.fst _ _) ⊆ Set.range U.u := by
    rw [hf]
    exact range_toFam _
  obtain ⟨B, _, _, C, _, _, α, h, hi, j, hj, ht, hy⟩ := exists_frameMap_nhds (U := U) y (f.left x)
    fun z hz ↦ by
      obtain ⟨z', hz'⟩ := exists_point_pull f y z x hz
      rw [← hz']
      exact hrf ⟨z', rfl⟩
  obtain ⟨q, hq⟩ := exists_spMap_lift j f x ht
  -- the algebra over `K`
  have hqD : ∃ θ : C →+* D, (∀ a, θ (α a) = αK a) ∧
      IsPushout (CommRingCat.ofHom (algebraMap B C)) (CommRingCat.ofHom q.toRingHom)
        (CommRingCat.ofHom θ) (CommRingCat.ofHom (algebraMap K D)) := by
    let := q.toRingHom.toAlgebra
    have : IsScalarTower R B K := .of_algebraMap_eq fun r ↦ (q.commutes r).symm
    obtain ⟨h', hi', e⟩ := isFam_baseChange (B' := K) hi
    have hqK : IsScalarTower.toAlgHom R B K = q := rfl
    obtain ⟨σ, hσ, hσ1, hσ2⟩ := exists_ringEquiv hi' hK.isFam (by
      rw [e, hqK, ← hy, ← pull_comp, hq, hf])
    refine ⟨σ.comp Algebra.TensorProduct.includeRight.toRingHom, hσ2, ?_⟩
    refine (CommRingCat.isPushout_tensorProduct B K C).flip.of_iso (Iso.refl _) (Iso.refl _)
      (Iso.refl _) (RingEquiv.ofBijective σ hσ).toCommRingCatIso ?_ ?_ ?_ ?_
    · rfl
    · rfl
    · rfl
    · ext c
      exact hσ1 c
  obtain ⟨θ, hθ, hp⟩ := hqD
  have hs := frameMap_snd (𝒳 := 𝒳) α h
  have : Module.Finite B C := by
    have := hi.finite
    rw [hs, IsFinite.SpecMap_iff] at this
    exact RingHom.finite_algebraMap.mp this
  have : Module.Flat B C := by
    have := hi.flat
    rw [hs, Flat.SpecMap_iff] at this
    exact RingHom.flat_algebraMap_iff.mp this
  have hr (p : PrimeSpectrum B) : Module.rankAtStalk (R := B) C p = g := by
    have := hi.rank p
    rw [hs] at this
    exact (Scheme.Hom.finrank_SpecMap_algebraMap B C p).symm.trans this
  obtain ⟨s, hs0, hfr⟩ := exists_isFrame_away hr h hK q θ hθ hp
  let l : B →ₐ[R] Localization.Away s := IsScalarTower.toAlgHom R B _
  obtain ⟨h', hi', e⟩ := isFam_baseChange (B' := Localization.Away s) hi
  obtain ⟨ψ, hψ⟩ := exists_pull_family hfr
  have hl : IsOpenImmersion (spMap l).left :=
    inferInstanceAs (IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (algebraMap B (Localization.Away s)))))
  have : IsOpenImmersion (spMap l ≫ j).left :=
    inferInstanceAs (IsOpenImmersion ((spMap l).left ≫ j.left))
  -- the point lies in the image
  let q' : Localization.Away s →ₐ[R] K := IsLocalization.liftAlgHom (M := Submonoid.powers s)
    (f := q) (by
      rintro ⟨_, n, rfl⟩
      exact isUnit_iff_ne_zero.mpr (by simpa using pow_ne_zero n hs0))
  have hq' : spMap q' ≫ spMap l = spMap q := by
    rw [← spMap_comp]
    congr 1
    ext c
    exact IsLocalization.lift_eq _ c
  obtain ⟨V, φ, hV, hφ⟩ := exists_opens_of_isOpenImmersion y (spMap l ≫ j) (spMap ψ) (by
    rw [hψ, pull_comp, hy]
    exact e) ((spMap q').left x)
  refine ⟨V, φ, ?_, hφ⟩
  rw [← hq, ← hq', Category.assoc, Over.comp_left, Scheme.Hom.comp_apply]
  exact hV

variable (U b) in
/-- The charts of the Hilbert functor are open. -/
theorem isChart_family : OverGluing.IsChart (F := famFunctor 𝒳 g) (family U b) := by
  refine .of_spread (glues 𝒳 g) (fun f f' h ↦ family_injective f f' h) fun {T T'} y f k h t ↦ ?_
  let K := T'.left.residueField t
  let i : Spec K ⟶ T'.left := T'.left.fromSpecResidueField t
  obtain ⟨_, hK⟩ := exists_eq_sp (i ≫ T'.hom)
  let a : Over.mk (i ≫ T'.hom) ⟶ T' := Over.homMk i rfl
  obtain ⟨x, hx⟩ : ∃ x, a.left x = t := ⟨IsLocalRing.closedPoint K,
    T'.left.fromSpecResidueField_apply t _⟩
  revert x
  generalize a = a
  revert a
  rw [hK]
  intro a x hx
  obtain ⟨q, hq⟩ := exists_spMap (a ≫ k)
  obtain ⟨D, _, _, α, hf, θ, -, -, e⟩ := exists_isFrame_pull q
  obtain ⟨V, φ, hV, hφ⟩ := exists_pull_family_nhds y hf (a ≫ f) 
    ((pull_comp a f y).trans ((congrArg (Fam.pull a) h.symm).trans
      ((pull_comp a k (family U b)).symm.trans (hq ▸ e)))) x
  refine ⟨V, φ, ?_, hφ⟩
  rw [← hx]
  rwa [Over.comp_left, Scheme.Hom.comp_apply] at hV

end SectionConjecture.PointHilbert
