import SectionConjecture.Standard.CoverSpecialization.ClosedFiber
import Mathlib.AlgebraicGeometry.EffectiveEpi
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified

/-!
# Torsors under finite groups, on field-valued points

For a finite étale morphism `r : P ⟶ X` with an action of a finite group `G` on `P` over `X`, being
a `G`-torsor (up to surjectivity) is a condition on field-valued points: `G` acts simply
transitively on the nonempty fibres of `P(k) → X(k)`, for all fields `k`. In this form it is easily
transported along base changes.

* `IsTorsorAction`: this condition.
* `IsTorsorAction.of_isIso`: it holds if `∐ P → P ×_X P` is an isomorphism.
* `IsTorsorAction.exists_app_eq`: invariant functions on `P` come from `X`.
* `IsTorsorAction.span_eq_top`: `G` acts freely on functions.
-/

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace

namespace SectionConjecture.Standard.CoverSpecialization

/-- An action of a group `G` on `P` over `X` (`a (g h)` is `a h` followed by `a g`) which is simply
transitive on the nonempty fibres of `P(k) → X(k)` for all fields `k`. -/
structure IsTorsorAction {P X : Scheme.{0}} (r : P ⟶ X) {G : Type} [Group G] (a : G → (P ⟶ P)) :
    Prop where
  comp (g : G) : a g ≫ r = r
  map_one : a 1 = 𝟙 P
  map_mul (g h : G) : a (g * h) = a h ≫ a g
  exists_eq (k : Type) [Field k] (p₁ p₂ : Spec (.of k) ⟶ P) (h : p₁ ≫ r = p₂ ≫ r) :
    ∃ g, p₁ = p₂ ≫ a g
  eq_one (k : Type) [Field k] (p : Spec (.of k) ⟶ P) (g : G) (h : p ≫ a g = p) : g = 1

/-- The action on functions of an action of `G` on `P` which is compatible with `h : P ⟶ X`. -/
@[reducible]
noncomputable def sectionAction {P X : Scheme.{0}} {G : Type} [Group G] {a : G → (P ⟶ P)}
    (h : P ⟶ X) (ha : ∀ g, a g ≫ h = h) (ha₁ : a 1 = 𝟙 P)
    (ha₂ : ∀ g h, a (g * h) = a h ≫ a g) (O : X.Opens) :
    MulSemiringAction G Γ(P, h ⁻¹ᵁ O) :=
  have hO (g : G) : h ⁻¹ᵁ O ≤ a g ⁻¹ᵁ h ⁻¹ᵁ O := by rw [← Scheme.Hom.comp_preimage, ha]
  { smul g x := (a g⁻¹).appLE _ _ (hO _) x
    one_smul x := by
      change (a 1⁻¹).appLE _ _ (hO _) x = x
      have h₁ : (𝟙 P : P ⟶ P).appLE (h ⁻¹ᵁ O) (h ⁻¹ᵁ O) le_rfl = 𝟙 _ := by
        simp [Scheme.Hom.appLE]
        exact P.presheaf.map_id _
      have h₂ : (a 1⁻¹).appLE (h ⁻¹ᵁ O) (h ⁻¹ᵁ O) (hO _) = 𝟙 _ := by
        simp only [inv_one, ha₁]
        exact h₁
      rw [h₂]
      rfl
    mul_smul g g' x := by
      change (a (g * g')⁻¹).appLE _ _ (hO _) x =
        (a g⁻¹).appLE _ _ (hO _) ((a g'⁻¹).appLE _ _ (hO _) x)
      rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]
      simp only [mul_inv_rev, ha₂]
    smul_zero g := _root_.map_zero ((a g⁻¹).appLE _ _ (hO _)).hom
    smul_add g := _root_.map_add ((a g⁻¹).appLE _ _ (hO _)).hom
    smul_one g := _root_.map_one ((a g⁻¹).appLE _ _ (hO _)).hom
    smul_mul g := _root_.map_mul ((a g⁻¹).appLE _ _ (hO _)).hom }

/-- A function on an affine scheme as a morphism to the affine line. -/
theorem exists_hom_polynomial {P : Scheme.{0}} (x : Γ(P, ⊤)) :
    ∃ (e : P ⟶ Spec (.of (Polynomial ℤ))) (t : Γ(Spec (.of (Polynomial ℤ)), ⊤)), e.appTop t = x ∧
      ∀ {Z : Scheme.{0}} (g₁ g₂ : Z ⟶ P), g₁.appTop x = g₂.appTop x → g₁ ≫ e = g₂ ≫ e := by
  let φ : CommRingCat.of (Polynomial ℤ) ⟶ Γ(P, ⊤) :=
    CommRingCat.ofHom (Polynomial.eval₂RingHom (Int.castRingHom _) x)
  refine ⟨P.toSpecΓ ≫ Spec.map φ, (Scheme.ΓSpecIso _).inv Polynomial.X, ?_, fun g₁ g₂ h ↦ ?_⟩
  · have : (Scheme.ΓSpecIso _).inv ≫ (P.toSpecΓ ≫ Spec.map φ).appTop = φ := by
      rw [Scheme.Hom.comp_appTop, ← Scheme.ΓSpecIso_inv_naturality_assoc]
      simp
    have h := congrArg (fun f ↦ f.hom Polynomial.X) this
    refine h.trans ?_
    exact Polynomial.eval₂_X _ _
  · rw [Scheme.toSpecΓ_naturality_assoc, Scheme.toSpecΓ_naturality_assoc, ← Spec.map_comp,
      ← Spec.map_comp]
    congr 2
    refine CommRingCat.hom_ext ?_
    apply Polynomial.ringHom_ext'
    · exact RingHom.ext_int _ _
    change g₁.appTop (Polynomial.eval₂ _ x _) = g₂.appTop (Polynomial.eval₂ _ x _)
    rwa [Polynomial.eval₂_X]

theorem topIso_hom_app {P X : Scheme.{0}} (r : P ⟶ X) (O : X.Opens) :
    O.topIso.hom ≫ r.app O = (r ∣_ O).appTop ≫ (r ⁻¹ᵁ O).topIso.hom := by
  rw [morphismRestrict_appTop]
  refine Eq.trans ?_ (Category.assoc (r.app (O.ι ''ᵁ ⊤)) (P.presheaf.map _)
    (P.presheaf.map (homOfLE (r ⁻¹ᵁ O).ι_image_top.ge).op)).symm
  exact (r.naturality (homOfLE O.ι_image_top.ge).op).trans
    (congrArg (r.app (O.ι ''ᵁ ⊤) ≫ ·) (P.presheaf.map_comp _ _))

namespace IsTorsorAction

variable {P X : Scheme.{0}} {r : P ⟶ X} {G : Type} [Group G] {a : G → (P ⟶ P)}

/-- The usual definition of a torsor implies the condition on field-valued points. -/
theorem of_isIso (ha : ∀ g, a g ≫ r = r) (ha₁ : a 1 = 𝟙 P) (ha₂ : ∀ g h, a (g * h) = a h ≫ a g)
    (hiso : IsIso (Sigma.desc fun g ↦ pullback.lift (a g) (𝟙 P) (by rw [ha g, Category.id_comp]) :
      (∐ fun _ : G ↦ P) ⟶ pullback r r)) : IsTorsorAction r a where
  comp := ha
  map_one := ha₁
  map_mul := ha₂
  exists_eq k _ p₁ p₂ h := by
    let D : (∐ fun _ : G ↦ P) ⟶ pullback r r :=
      Sigma.desc fun g ↦ pullback.lift (a g) (𝟙 P) (by rw [ha g, Category.id_comp])
    have : IsIso D := hiso
    let q : Spec (.of k) ⟶ ∐ fun _ : G ↦ P := pullback.lift p₁ p₂ h ≫ inv D
    obtain ⟨g, y, hy⟩ := (sigmaOpenCover fun _ : G ↦ P).exists_eq (q (IsLocalRing.closedPoint k))
    have hr : Set.range q ⊆ Set.range (Sigma.ι (fun _ : G ↦ P) g) := by
      rintro _ ⟨z, rfl⟩
      rw [Subsingleton.elim z (IsLocalRing.closedPoint k)]
      exact ⟨y, hy⟩
    let l := IsOpenImmersion.lift (Sigma.ι (fun _ : G ↦ P) g) q hr
    have hl : l ≫ Sigma.ι (fun _ : G ↦ P) g = q := IsOpenImmersion.lift_fac ..
    have hq : l ≫ pullback.lift (a g) (𝟙 P) (by rw [ha g, Category.id_comp]) =
        pullback.lift p₁ p₂ h := by
      have : Sigma.ι (fun _ : G ↦ P) g ≫ D = pullback.lift (a g) (𝟙 P) _ := Sigma.ι_comp_desc _ _
      rw [← this, reassoc_of% hl]
      simp [q]
    have h₁ := congrArg (· ≫ pullback.fst r r) hq
    have h₂ := congrArg (· ≫ pullback.snd r r) hq
    simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd, Category.comp_id] at h₁ h₂
    exact ⟨g, by rw [← h₁, h₂]⟩
  eq_one k _ p g h := by
    let D : (∐ fun _ : G ↦ P) ⟶ pullback r r :=
      Sigma.desc fun g ↦ pullback.lift (a g) (𝟙 P) (by rw [ha g, Category.id_comp])
    have : IsIso D := hiso
    have hD (g : G) : Sigma.ι (fun _ : G ↦ P) g ≫ D =
        pullback.lift (a g) (𝟙 P) (by rw [ha g, Category.id_comp]) := Sigma.ι_comp_desc _ _
    have h' : p ≫ Sigma.ι (fun _ : G ↦ P) g = p ≫ Sigma.ι (fun _ : G ↦ P) 1 := by
      rw [← cancel_mono D, Category.assoc, Category.assoc, hD, hD]
      apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc, pullback.lift_fst, pullback.lift_fst, h, ha₁,
          Category.comp_id]
      · rw [Category.assoc, Category.assoc, pullback.lift_snd, pullback.lift_snd]
    by_contra hne
    exact (isEmpty_of_commSq_sigmaι_of_ne ⟨h'⟩ hne).false (IsLocalRing.closedPoint k)

variable (ht : IsTorsorAction r a)
include ht

/-- Two morphisms to `P` with the same composition with `r` differ locally by an element of `G`. -/
theorem exists_opens_eq [LocallyOfFiniteType r] [FormallyUnramified r] {Z : Scheme.{0}}
    (g₁ g₂ : Z ⟶ P) (h : g₁ ≫ r = g₂ ≫ r) (z : Z) :
    ∃ (V : Z.Opens) (_ : z ∈ V) (g : G), V.ι ≫ g₁ = V.ι ≫ g₂ ≫ a g := by
  let p := Z.fromSpecResidueField z
  obtain ⟨g, hg⟩ := ht.exists_eq (Z.residueField z) (p ≫ g₁) (p ≫ g₂) (by simp [h])
  let l : Z ⟶ pullback r r := pullback.lift g₁ (g₂ ≫ a g) (by rw [h, Category.assoc, ht.comp])
  have hl : p ≫ l = (p ≫ g₁) ≫ pullback.diagonal r := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, pullback.lift_fst, pullback.diagonal_fst,
        Category.comp_id]
    · rw [Category.assoc, Category.assoc, pullback.lift_snd, pullback.diagonal_snd,
        Category.comp_id, hg, Category.assoc]
  let V : Z.Opens := l ⁻¹ᵁ (pullback.diagonal r).opensRange
  refine ⟨V, ?_, g, ?_⟩
  · change l z ∈ Set.range (pullback.diagonal r)
    have hz : p (IsLocalRing.closedPoint _) = z := Z.fromSpecResidueField_apply z _
    have hz' := congrArg (fun f : Spec (Z.residueField z) ⟶ _ ↦ f (IsLocalRing.closedPoint _)) hl
    exact ⟨(p ≫ g₁) (IsLocalRing.closedPoint _), hz'.symm.trans (congrArg l hz)⟩
  · have hr : Set.range (V.ι ≫ l) ⊆ Set.range (pullback.diagonal r) := by
      rintro _ ⟨v, rfl⟩
      exact v.2
    have hm := IsOpenImmersion.lift_fac (pullback.diagonal r) (V.ι ≫ l) hr
    have h₁ := congrArg (· ≫ pullback.fst r r) hm
    have h₂ := congrArg (· ≫ pullback.snd r r) hm
    simp only [Category.assoc, pullback.diagonal_fst, pullback.diagonal_snd, l, pullback.lift_fst,
      pullback.lift_snd, Category.comp_id] at h₁ h₂
    rw [← h₁, ← h₂]

/-- **Invariant functions descend.** -/
theorem exists_app_eq [IsAffineHom r] [LocallyOfFiniteType r] [FormallyUnramified r] [Flat r]
    [Surjective r] {O : X.Opens} (hO : IsAffineOpen O) (x : Γ(P, r ⁻¹ᵁ O))
    (hx : ∀ g, (a g).appLE (r ⁻¹ᵁ O) (r ⁻¹ᵁ O)
        (by rw [← Scheme.Hom.comp_preimage, ht.comp]) x = x) :
    ∃ y, r.app O y = x := by
  let P' := r ⁻¹ᵁ O
  have hP' : IsAffineOpen P' := hO.preimage r
  have : IsAffine P' := hP'
  have : IsAffine O := hO
  let x' : Γ(P', ⊤) := P'.topIso.inv x
  have key {Z : Scheme.{0}} (g₁ g₂ : Z ⟶ P') (g : G) (h : g₁ ≫ P'.ι = g₂ ≫ P'.ι ≫ a g) :
      g₁.appTop x' = g₂.appTop x' := by
    have h₁ (g₁ : Z ⟶ P') : g₁.appTop x' = (g₁ ≫ P'.ι).appLE P' ⊤ (by simp) x := by
      have h₂ : P'.ι.appLE P' ⊤ (by simp) = P'.topIso.inv := by
        simp only [Scheme.Hom.appLE, Scheme.Opens.ι_app, Scheme.Opens.toScheme_presheaf_map]
        exact (P.presheaf.map_comp _ _).symm.trans rfl
      rw [← Scheme.Hom.appLE_comp_appLE _ _ P' ⊤ ⊤ (by simp) le_top, h₂]
      rw [CommRingCat.comp_apply, Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
      rfl
    have h₃ : (g₁ ≫ P'.ι).appLE P' ⊤ (by simp) =
        (a g).appLE P' P' (by rw [← Scheme.Hom.comp_preimage, ht.comp]) ≫
          (g₂ ≫ P'.ι).appLE P' ⊤ (by simp) := by
      rw [Scheme.Hom.appLE_comp_appLE]
      simp only [h, Category.assoc]
    rw [h₁, h₁, h₃, CommRingCat.comp_apply, hx]
  obtain ⟨e, t, ht', he⟩ := exists_hom_polynomial x'
  have : Surjective (r ∣_ O) := MorphismProperty.of_isPullback (P := @Surjective)
    (isPullback_morphismRestrict r O).flip inferInstance
  have : IsRegularEpi (r ∣_ O) := isRegularEpi_of_flat_of_surjective_of_isAffine _
  have hw {Z : Scheme.{0}} (g₁ g₂ : Z ⟶ P') (h : g₁ ≫ r ∣_ O = g₂ ≫ r ∣_ O) :
      g₁ ≫ e = g₂ ≫ e := by
    have h' : (g₁ ≫ P'.ι) ≫ r = (g₂ ≫ P'.ι) ≫ r := by
      have := congrArg (· ≫ O.ι) h
      simpa only [Category.assoc, morphismRestrict_ι] using this
    choose V hV g hg using ht.exists_opens_eq _ _ h'
    refine Scheme.Cover.hom_ext (Z.openCoverOfIsOpenCover V
      (IsOpenCover.mk (top_unique fun z _ ↦ Opens.mem_iSup.mpr ⟨z, hV z⟩))) _ _ fun z ↦ ?_
    change (V z).ι ≫ _ = (V z).ι ≫ _
    rw [← Category.assoc, ← Category.assoc]
    refine he _ _ (key _ _ (g z) ?_)
    simpa only [Category.assoc] using hg z
  obtain ⟨d, hd⟩ := IsRegularEpi.exists_of_isKernelPair (r ∣_ O) (IsPullback.of_hasPullback _ _) e
    (hw _ _ pullback.condition)
  refine ⟨O.topIso.hom (d.appTop t), ?_⟩
  have h₁ : (r ∣_ O).appTop (d.appTop t) = x' := by
    rw [← ht', ← hd, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  have h₂ : O.topIso.hom ≫ r.app O = (r ∣_ O).appTop ≫ P'.topIso.hom :=
    topIso_hom_app r O
  rw [← CommRingCat.comp_apply, h₂, CommRingCat.comp_apply, h₁]
  change (P'.topIso.inv ≫ P'.topIso.hom) x = x
  rw [Iso.inv_hom_id]
  rfl

/-- **`G` acts freely on functions.** -/
theorem span_eq_top {U : P.Opens} (hU : IsAffineOpen U) (g : G) (hg : g ≠ 1)
    (hUg : U ≤ a g ⁻¹ᵁ U) :
    Ideal.span (Set.range fun x : Γ(P, U) ↦ (a g).appLE U U hUg x - x) = ⊤ := by
  by_contra h
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ h
  let q : Γ(P, U) ⟶ .of M.ResidueField := CommRingCat.ofHom (algebraMap _ _)
  have hq : (a g).appLE U U hUg ≫ q = q := by
    ext x
    have := hle (Ideal.subset_span ⟨x, rfl⟩)
    rw [← Ideal.algebraMap_residueField_eq_zero, map_sub, sub_eq_zero] at this
    exact this
  refine hg (ht.eq_one M.ResidueField (Spec.map q ≫ hU.fromSpec) g ?_)
  rw [Category.assoc, ← IsAffineOpen.SpecMap_appLE_fromSpec (a g) hU hU hUg, ← Spec.map_comp_assoc,
    hq]

end IsTorsorAction

end SectionConjecture.Standard.CoverSpecialization
