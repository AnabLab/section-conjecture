import SectionConjecture.PartI.JetPoints
import Mathlib.AlgebraicGeometry.RelativeGluing

/-!
# Gluing jets over a directed open cover

Reduction along the zeroth Witt coordinate takes jets to the original scheme.
For an open immersion the square of reduction maps is cartesian, since a point
of a Witt thickening lies in an open if and only if its reduction does.
These squares give the relative gluing data for the affine charts in §2, Lemma 2.3.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace SectionConjecture.LocalCover

/-- An open cover pulls back along an affine test map to a cover by principal opens. -/
theorem exists_basicOpen_refinement {R : Type} [CommRing R] {Z : Scheme}
    (𝒰 : Z.OpenCover) (h : Spec (.of R) ⟶ Z) :
    ∃ (r : PrimeSpectrum R → R) (i : PrimeSpectrum R → 𝒰.I₀),
      Ideal.span (Set.range r) = ⊤ ∧ ∀ a,
      Set.range (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (r a)))) ≫ h) ⊆
        Set.range (𝒰.f (i a)) := by
  let i (x : PrimeSpectrum R) := 𝒰.idx (h x)
  have ex (x : PrimeSpectrum R) :
      ∃ s : R, x ∈ PrimeSpectrum.basicOpen s ∧
        (PrimeSpectrum.basicOpen s : Set (PrimeSpectrum R)) ⊆ h ⁻¹' Set.range (𝒰.f (i x)) := by
    have hx : x ∈ h ⁻¹' Set.range (𝒰.f (i x)) := 𝒰.covers (h x)
    obtain ⟨_, ⟨_, ⟨s, rfl⟩, rfl⟩, hsx, hsub⟩ :=
      PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hx
        ((𝒰.f (i x)).isOpenEmbedding.isOpen_range.preimage h.continuous)
    exact ⟨s, hsx, hsub⟩
  choose r hr hs using ex
  have hb : (⨆ x, PrimeSpectrum.basicOpen (r x)) = ⊤ :=
    top_unique fun x _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hr x⟩
  refine ⟨r, i, PrimeSpectrum.iSup_basicOpen_eq_top_iff.mp hb, ?_⟩
  rintro a _ ⟨y, rfl⟩
  apply hs a
  rw [← PrimeSpectrum.localization_away_comap_range (Localization.Away (r a)) (r a)]
  exact ⟨y, rfl⟩

/-- Two affine test maps into members of a locally directed open cover that agree on the
target factor through common refinements after restricting to principal opens. -/
theorem exists_basicOpen_refinement_of_agree {R : Type} [CommRing R] {Z : Scheme}
    (𝒰 : Z.OpenCover) [Category 𝒰.I₀] [𝒰.LocallyDirected]
    {i j : 𝒰.I₀} (h₁ : Spec (.of R) ⟶ 𝒰.X i) (h₂ : Spec (.of R) ⟶ 𝒰.X j)
    (h : h₁ ≫ 𝒰.f i = h₂ ≫ 𝒰.f j) :
    ∃ (r : PrimeSpectrum R → R) (k : PrimeSpectrum R → 𝒰.I₀),
      Ideal.span (Set.range r) = ⊤ ∧ ∀ a, ∃ (hi : k a ⟶ i) (hj : k a ⟶ j)
        (ℓ : Spec (.of (Localization.Away (r a))) ⟶ 𝒰.X (k a)),
      ℓ ≫ 𝒰.trans hi =
        Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (r a)))) ≫ h₁ ∧
      ℓ ≫ 𝒰.trans hj =
        Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (r a)))) ≫ h₂ := by
  let s := pullback.lift h₁ h₂ h
  let V := 𝒰.intersectionOfLocallyDirected i j
  obtain ⟨r, v, hr, hv⟩ := exists_basicOpen_refinement V s
  refine ⟨r, fun a ↦ (v a).1, hr, fun a ↦ ?_⟩
  let t := Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (r a))))
  let ℓ := IsOpenImmersion.lift (V.f (v a)) (t ≫ s) (hv a)
  have hl : ℓ ≫ V.f (v a) = t ≫ s := IsOpenImmersion.lift_fac _ _ _
  refine ⟨(v a).2.1, (v a).2.2, ℓ, ?_, ?_⟩
  · have hvf : V.f (v a) ≫ pullback.fst (𝒰.f i) (𝒰.f j) = 𝒰.trans (v a).2.1 :=
      pullback.lift_fst _ _ _
    have hsf : s ≫ pullback.fst (𝒰.f i) (𝒰.f j) = h₁ := pullback.lift_fst _ _ _
    have hlf := congrArg (· ≫ pullback.fst (𝒰.f i) (𝒰.f j)) hl
    rw [Category.assoc, Category.assoc, hvf, hsf] at hlf
    exact hlf
  · have hvs : V.f (v a) ≫ pullback.snd (𝒰.f i) (𝒰.f j) = 𝒰.trans (v a).2.2 :=
      pullback.lift_snd _ _ _
    have hss : s ≫ pullback.snd (𝒰.f i) (𝒰.f j) = h₂ := pullback.lift_snd _ _ _
    have hls := congrArg (· ≫ pullback.snd (𝒰.f i) (𝒰.f j)) hl
    rw [Category.assoc, Category.assoc, hvs, hss] at hls
    exact hls

end SectionConjecture.LocalCover

noncomputable section
open CategoryTheory AlgebraicGeometry Limits

namespace SectionConjecture.LocalCover

variable (p : ℕ) [Fact p.Prime]

variable {p}
local notation "F̄" => AlgebraicClosure (ZMod p)

variable {O : Type} [CommRing O]
variable {𝒵 𝒵' : Over (Spec (.of O))}

namespace JetScheme

/-- Reduction of a jet along the first Witt coordinate. -/
theorem exists_reduction {θ : O →+* WittVector p (AlgebraicClosure (ZMod p))}
    (J : JetScheme p θ 𝒵) :
    ∃ π : J.sch.left ⟶ 𝒵.left, ∀ (R : Type) [CommRing R] [Algebra F̄ R]
      (x : SAV.spec F̄ R ⟶ J.sch), x.left ≫ π =
        Spec.map (CommRingCat.ofHom (wittZero p R)) ≫ (J.equiv R x).left := by
  let G : Over (Spec (.of F̄)) :=
    Over.mk (Limits.prod.fst (X := J.sch.left) (Y := 𝒵.left) ≫ J.sch.hom)
  let Φ (R : Type) [CommRing R] [Algebra F̄ R] (x : SAV.spec F̄ R ⟶ J.sch) :
      SAV.spec F̄ R ⟶ G :=
    Over.homMk (Limits.prod.lift x.left
      (Spec.map (CommRingCat.ofHom (wittZero p R)) ≫ (J.equiv R x).left))
      (by change _ ≫ Limits.prod.fst ≫ J.sch.hom = _
          rw [Limits.prod.lift_fst_assoc, Over.w])
  have hΦ : AffinePoints.IsNat Φ := by
    apply AffinePoints.isNat_of_specMap
    intro R T _ _ _ _ g x
    apply Over.OverMorphism.ext
    apply Limits.prod.hom_ext
    · simp [Φ]
    · have h := congrArg Over.Hom.left (J.equiv_naturality g x)
      change (J.equiv T (SAV.specMap g ≫ x)).left =
        Spec.map (CommRingCat.ofHom (truncatedWittMap p g.toRingHom)) ≫ (J.equiv R x).left at h
      simp only [Φ, Over.homMk_left, Over.comp_left, Limits.prod.lift_snd, Category.assoc, h]
      change _ = Spec.map (CommRingCat.ofHom g.toRingHom) ≫ _
      rw [← Category.assoc, ← Spec.map_comp, ← Category.assoc, ← Spec.map_comp,
        ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, wittZero_comp_truncatedWittMap]
  refine ⟨(AffinePoints.glue Φ hΦ).left ≫ Limits.prod.snd, fun R _ _ x ↦ ?_⟩
  have he := congrArg Over.Hom.left (AffinePoints.comp_glue Φ hΦ R x)
  rw [← Category.assoc, ← Over.comp_left, he]
  exact Limits.prod.lift_snd _ _

variable {θ : O →+* WittVector p (AlgebraicClosure (ZMod p))}
  {𝒵'' : Over (Spec (.of O))} (J : JetScheme p θ 𝒵) (J' : JetScheme p θ 𝒵')
  (J'' : JetScheme p θ 𝒵'')

/-- The map from the jet scheme to the original scheme induced by the zeroth Witt coordinate. -/
def reduction : J.sch.left ⟶ 𝒵.left := (exists_reduction J).choose

/-- On test points, reduction restricts a Witt-vector point along the zeroth coordinate. -/
theorem reduction_apply (R : Type) [CommRing R] [Algebra F̄ R] (x : SAV.spec F̄ R ⟶ J.sch) :
    x.left ≫ J.reduction = Spec.map (CommRingCat.ofHom (wittZero p R)) ≫ (J.equiv R x).left :=
  (exists_reduction J).choose_spec R x

/-- The jet of a morphism between two schemes over the Witt base. -/
def map (f : 𝒵 ⟶ 𝒵') : J.sch ⟶ J'.sch := (J.exists_isHom J' f).choose

/-- On test points, the jet of a morphism acts by postcomposition. -/
theorem map_apply (f : 𝒵 ⟶ 𝒵') (R : Type) [CommRing R] [Algebra F̄ R]
    (x : SAV.spec F̄ R ⟶ J.sch) :
    J'.equiv R (x ≫ J.map J' f) = J.equiv R x ≫ f :=
  (J.exists_isHom J' f).choose_spec R x

/-- Taking jets preserves identities. -/
theorem map_id : J.map J (𝟙 𝒵) = 𝟙 J.sch := by
  apply AffinePoints.hom_ext
  intro R _ _ x
  apply (J.equiv R).injective
  rw [map_apply, Category.comp_id, Category.comp_id]

/-- Taking jets preserves composition. -/
theorem map_comp (f : 𝒵 ⟶ 𝒵') (g : 𝒵' ⟶ 𝒵'') :
    J.map J'' (f ≫ g) = J.map J' f ≫ J'.map J'' g := by
  apply AffinePoints.hom_ext
  intro R _ _ x
  apply (J''.equiv R).injective
  rw [← Category.assoc, map_apply, map_apply, map_apply, Category.assoc]

/-- Reduction is natural in morphisms of the original schemes. -/
theorem map_reduction (f : 𝒵 ⟶ 𝒵') :
    (J.map J' f).left ≫ J'.reduction = J.reduction ≫ f.left := by
  apply AffinePoints.left_ext
  intro R _ _ x
  rw [← Category.assoc, ← Over.comp_left, reduction_apply, map_apply, Over.comp_left,
    ← Category.assoc, ← Category.assoc x.left, reduction_apply]

/-- A Witt-vector point lifts to an open subscheme whenever its reduction does. -/
theorem exists_wittLift_of_reduction (f : 𝒵 ⟶ 𝒵') [IsOpenImmersion f.left]
    (R : Type) [CommRing R] [Algebra F̄ R]
    (x : specOver (wittBase p θ R) ⟶ 𝒵') (y : Spec (.of R) ⟶ 𝒵.left)
    (h : Spec.map (CommRingCat.ofHom (wittZero p R)) ≫ x.left = y ≫ f.left) :
    ∃ z : specOver (wittBase p θ R) ⟶ 𝒵, z ≫ f = x ∧
      Spec.map (CommRingCat.ofHom (wittZero p R)) ≫ z.left = y := by
  let w := Spec.map (CommRingCat.ofHom (wittZero p R))
  have hp : (p : R) = 0 := by
    let a := (algebraMap F̄ R).comp (algebraMap (ZMod p) F̄)
    rw [← map_natCast a, CharP.cast_eq_zero (ZMod p) p, map_zero]
  have hs : Function.Surjective w := (isHomeomorph_comap_wittZero p hp).surjective
  have hr : Set.range x.left ⊆ Set.range f.left := by
    rintro _ ⟨a, rfl⟩
    obtain ⟨b, hb⟩ := hs a
    have hb' : x.left (w b) = f.left (y b) :=
      congrArg (fun g : Spec (.of R) ⟶ 𝒵'.left ↦ g b) h
    exact ⟨y b, hb'.symm.trans (congrArg x.left hb)⟩
  let l := IsOpenImmersion.lift f.left x.left hr
  have hl : l ≫ f.left = x.left := IsOpenImmersion.lift_fac _ _ _
  have hlw : l ≫ 𝒵.hom = (specOver (wittBase p θ R)).hom := by
    rw [← Over.w f, ← Category.assoc, hl, Over.w]
  refine ⟨Over.homMk l hlw, Over.OverMorphism.ext hl, ?_⟩
  apply (cancel_mono f.left).mp
  change (w ≫ l) ≫ f.left = y ≫ f.left
  rw [Category.assoc, hl, h]

/-- The jet of an open immersion is its pullback along reduction to the first Witt coordinate. -/
theorem isPullback_map_reduction (f : 𝒵 ⟶ 𝒵') [IsOpenImmersion f.left] :
    IsPullback (J.map J' f).left J.reduction J'.reduction f.left := by
  let a := pullback.fst J'.reduction f.left
  let b := pullback.snd J'.reduction f.left
  let T : Over (Spec (.of F̄)) := Over.mk (a ≫ J'.sch.hom)
  let l : J.sch.left ⟶ T.left := pullback.lift (J.map J' f).left J.reduction (J.map_reduction J' f)
  have hla : l ≫ a = (J.map J' f).left := pullback.lift_fst _ _ _
  have hlb : l ≫ b = J.reduction := pullback.lift_snd _ _ _
  let q : J.sch ⟶ T := Over.homMk l (by rw [show T.hom = a ≫ J'.sch.hom from rfl,
    ← Category.assoc, hla, Over.w])
  have hbij (R : Type) [CommRing R] [Algebra F̄ R] :
      Function.Bijective (fun x : SAV.spec F̄ R ⟶ J.sch ↦ x ≫ q) := by
    constructor
    · intro x y he
      have hm : x ≫ J.map J' f = y ≫ J.map J' f := by
        apply Over.OverMorphism.ext
        have e := congrArg (fun g : SAV.spec F̄ R ⟶ T ↦ g.left ≫ a) he
        simpa only [Over.comp_left, Category.assoc, show q.left = l from rfl, hla] using e
      have e := congrArg (J'.equiv R) hm
      rw [J.map_apply, J.map_apply] at e
      apply (J.equiv R).injective
      apply Over.OverMorphism.ext
      exact (cancel_mono f.left).mp (congrArg Over.Hom.left e)
    · intro t
      let x : SAV.spec F̄ R ⟶ J'.sch := Over.homMk (t.left ≫ a) (by
        rw [Category.assoc]; exact Over.w t)
      have hx : Spec.map (CommRingCat.ofHom (wittZero p R)) ≫ (J'.equiv R x).left =
          (t.left ≫ b) ≫ f.left := by
        rw [← J'.reduction_apply R x]
        change (t.left ≫ a) ≫ J'.reduction = _
        simp only [Category.assoc]
        rw [show a ≫ J'.reduction = b ≫ f.left from pullback.condition]
      obtain ⟨z, hzf, hzy⟩ := exists_wittLift_of_reduction f R (J'.equiv R x) (t.left ≫ b) hx
      let u := (J.equiv R).symm z
      have hu : J.equiv R u = z := (J.equiv R).apply_symm_apply z
      have huf : u ≫ J.map J' f = x := (J'.equiv R).injective (by rw [J.map_apply, hu, hzf])
      have huy : u.left ≫ J.reduction = t.left ≫ b := by rw [J.reduction_apply, hu, hzy]
      refine ⟨u, Over.OverMorphism.ext ?_⟩
      apply pullback.hom_ext
      · change (u ≫ q).left ≫ a = t.left ≫ a
        have e := congrArg Over.Hom.left huf
        change u.left ≫ (J.map J' f).left = t.left ≫ a at e
        simpa only [Over.comp_left, Category.assoc, show q.left = l from rfl, hla] using e
      · change (u ≫ q).left ≫ b = t.left ≫ b
        simpa only [Over.comp_left, Category.assoc, show q.left = l from rfl, hlb] using huy
  let Φ (R : Type) [CommRing R] [Algebra F̄ R] := Equiv.ofBijective _ (hbij R)
  have hΦ : AffinePoints.IsNat (fun R _ _ ↦ Φ R) := fun _ _ _ _ _ _ g x ↦ Category.assoc g x q
  have e : (AffinePoints.iso Φ hΦ).hom = q :=
    AffinePoints.hom_ext fun R _ _ x ↦ AffinePoints.comp_iso_hom Φ hΦ R x
  have : IsIso q := e ▸ inferInstance
  have : IsIso l := inferInstanceAs (IsIso ((Over.forget (Spec (.of F̄))).map q))
  exact IsPullback.of_iso_pullback ⟨J.map_reduction J' f⟩ (asIso l) hla hlb

section Gluing

variable {S : Over (Spec (.of O))} (𝒰 : S.left.OpenCover)

/-- A chart of a cover, viewed over the given base. -/
abbrev chart (i : 𝒰.I₀) := Over.mk (𝒰.f i ≫ S.hom)

variable [Category 𝒰.I₀] [𝒰.LocallyDirected]

/-- An inclusion between charts over the base. -/
def transition {i j : 𝒰.I₀} (f : i ⟶ j) : chart (S := S) 𝒰 i ⟶ chart (S := S) 𝒰 j :=
  Over.homMk (𝒰.trans f) (by
    change 𝒰.trans f ≫ 𝒰.f j ≫ S.hom = 𝒰.f i ≫ S.hom
    rw [← Category.assoc, 𝒰.trans_map])

/-- The identity transition induces the identity on the chart over the base. -/
theorem transition_id (i : 𝒰.I₀) : transition (S := S) 𝒰 (𝟙 i) = 𝟙 _ :=
  Over.OverMorphism.ext (𝒰.trans_id i)

/-- Composition of chart transitions agrees with composition over the base. -/
theorem transition_comp {i j k : 𝒰.I₀} (f : i ⟶ j) (g : j ⟶ k) :
    transition (S := S) 𝒰 (f ≫ g) = transition 𝒰 f ≫ transition 𝒰 g :=
  Over.OverMorphism.ext (𝒰.trans_comp f g)

variable (L : ∀ i, JetScheme p θ (chart (S := S) 𝒰 i))

/-- The diagram of jets over a locally directed cover. -/
def diagram : 𝒰.I₀ ⥤ Scheme where
  obj i := (L i).sch.left
  map {i j} f := ((L i).map (L j) (transition 𝒰 f)).left
  map_id i := by rw [transition_id, map_id]; rfl
  map_comp {i j k} f g := by rw [transition_comp, map_comp (L i) (L j) (L k)]; rfl

/-- The zeroth Witt coordinate gives a natural transformation to the diagram of charts. -/
def reductionNat : diagram 𝒰 L ⟶ 𝒰.functorOfLocallyDirected where
  app i := (L i).reduction
  naturality i j f := map_reduction (L i) (L j) (transition 𝒰 f)

/-- The pullback condition on reduction for a system of jets. -/
abbrev Squares : Prop := ∀ {i j : 𝒰.I₀} (f : i ⟶ j),
    IsPullback ((L i).map (L j) (transition 𝒰 f)).left (L i).reduction (L j).reduction
      (𝒰.trans f)

variable (h : Squares 𝒰 L)

/-- Glue the chart jets by their pullback squares. -/
def glueData : Scheme.Cover.RelativeGluingData 𝒰 where
  functor := diagram 𝒰 L
  natTrans := reductionNat 𝒰 L
  equifibered := fun _ _ f ↦ h f

variable [Small.{0} 𝒰.I₀] [Quiver.IsThin 𝒰.I₀]

/-- The residue field structure maps agree along the transitions. -/
def residueCocone : Cocone (diagram 𝒰 L) where
  pt := Spec (.of F̄)
  ι :=
    { app := fun i ↦ (L i).sch.hom
      naturality := fun i j f ↦
        (Over.w ((L i).map (L j) (transition 𝒰 f))).trans (Category.comp_id _).symm }

/-- The glued jet scheme over the residue field. -/
def globalJet : Over (Spec (.of F̄)) :=
  Over.mk (colimit.desc (glueData 𝒰 L h).functor (residueCocone 𝒰 L))

/-- The inclusion of the jet of a chart in the glued scheme. -/
def incl (i : 𝒰.I₀) : (L i).sch ⟶ globalJet 𝒰 L h :=
  Over.homMk (colimit.ι (glueData 𝒰 L h).functor i)
    (colimit.ι_desc (show Cocone (glueData 𝒰 L h).functor from residueCocone 𝒰 L) i)

/-- Chart inclusions in the glued jet scheme are compatible with transitions. -/
theorem incl_comp {i j : 𝒰.I₀} (f : i ⟶ j) :
    (L i).map (L j) (transition 𝒰 f) ≫ incl 𝒰 L h j = incl 𝒰 L h i :=
  Over.OverMorphism.ext (colimit.w (glueData 𝒰 L h).functor f)

/-- Over each chart the glued scheme recovers the original jet scheme. -/
theorem incl_pullback (i : 𝒰.I₀) :
    IsPullback (L i).reduction (incl 𝒰 L h i).left (𝒰.f i) (glueData 𝒰 L h).toBase :=
  (glueData 𝒰 L h).isPullback_natTrans_ι_toBase i

/-- Inclusion of the base chart. -/
def baseIncl (i : 𝒰.I₀) : chart (S := S) 𝒰 i ⟶ S :=
  Over.homMk (𝒰.f i) rfl

omit [Small.{0} 𝒰.I₀] [Quiver.IsThin 𝒰.I₀] in
/-- Transitions respect the inclusions of the original charts. -/
theorem transition_baseIncl {i j : 𝒰.I₀} (f : i ⟶ j) :
    transition (S := S) 𝒰 f ≫ baseIncl 𝒰 j = baseIncl 𝒰 i :=
  Over.OverMorphism.ext (𝒰.trans_map f)

instance baseIncl_open (i : 𝒰.I₀) : IsOpenImmersion (baseIncl (S := S) 𝒰 i).left :=
  inferInstanceAs (IsOpenImmersion (𝒰.f i))

instance incl_open (i : 𝒰.I₀) : IsOpenImmersion (incl 𝒰 L h i).left :=
  (glueData 𝒰 L h).cover.map_prop i

/-- A morphism over the base with image in an open chart factors through it. -/
theorem lift_to_chart {B : Scheme} {X Y T : Over B} (f : X ⟶ Y)
    [IsOpenImmersion f.left] (x : T ⟶ Y) (hx : Set.range x.left ⊆ Set.range f.left) :
    ∃ z : T ⟶ X, z ≫ f = x := by
  let t := IsOpenImmersion.lift f.left x.left hx
  have ht : t ≫ f.left = x.left := IsOpenImmersion.lift_fac _ _ _
  have hb : t ≫ X.hom = T.hom := by
    rw [← Over.w f, ← Category.assoc, ht, Over.w]
  exact ⟨Over.homMk t hb, Over.OverMorphism.ext ht⟩

/-- A point of the glued scheme lying over a chart lifts to the chart jet. -/
theorem lift_incl {T : Over (Spec (.of F̄))} (x : T ⟶ globalJet 𝒰 L h) (i : 𝒰.I₀)
    (hx : Set.range (x.left ≫ (glueData 𝒰 L h).toBase) ⊆ Set.range (𝒰.f i)) :
    ∃ z : T ⟶ (L i).sch, z ≫ incl 𝒰 L h i = x := by
  apply lift_to_chart
  rintro _ ⟨a, rfl⟩
  change x.left a ∈ Set.range (colimit.ι (glueData 𝒰 L h).functor i)
  rw [← (glueData 𝒰 L h).preimage_toBase_eq_range_ι]
  exact hx ⟨a, rfl⟩

end Gluing

end JetScheme
end SectionConjecture.LocalCover
end
