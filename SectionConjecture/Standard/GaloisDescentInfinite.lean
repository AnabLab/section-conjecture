import SectionConjecture.Standard.GaloisDescentHom
import Mathlib.AlgebraicGeometry.AffineTransitionLimit
import Mathlib.FieldTheory.Galois.GaloisClosure

/-!
# Galois descent of morphisms along an infinite Galois extension

Draft §5, splitglobal.tex l.15–20: "The unique pointed geometric isomorphism of the covers thus
descends." Over a field `k` (in the draft a completion `K_w`), the isomorphism is first built
over an algebraic closure `k̄`, an infinite Galois extension of `k`.
`existsUnique_galoisDescent_hom` (`Standard/GaloisDescentHom.lean`) descends along finite Galois
extensions; this file proves the extension to infinite ones, for morphisms of schemes of finite
presentation (`exists_galoisDescent_hom_of_isGalois`).

The proof has three parts:
* `isLimitPullbackDiagramCone`: base change along `X → S` preserves limits of connected diagrams
  over `S`;
* `isColimitFiniteGaloisCocone`: a Galois extension `L/K` is the colimit of its finite Galois
  subextensions `E`. So `Spec L` is the limit of the `Spec E`, and `X_L` that of the `X_E`;
* `exists_galoisDescent_hom_of_comp_eq`: a morphism `X_L → Y_L` that commutes with `Gal(L/K)` and
  comes from a morphism `X_E → Y` descends to `K`, by finite Galois descent along `E/K`.

Mathlib's `Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation` (EGA IV₃ 8.8.2) connects
them: `X_L → Y` factors through some `X_E`, as `Y` is locally of finite presentation over `K`.
-/

namespace SectionConjecture.Standard

open AlgebraicGeometry CategoryTheory Limits

section PullbackDiagram

variable {I C : Type*} [Category* I] [Category* C] [HasPullbacks C] {X S : C} (x : X ⟶ S)

/-- For `g : W ⟶ V` over `S`, the square of `X ×_S W ⟶ X ×_S V` over `W ⟶ V` is a pullback. -/
theorem isPullback_pullback_map {W V : C} {s : W ⟶ S} {s' : V ⟶ S} (g : W ⟶ V)
    (h : g ≫ s' = s) :
    IsPullback (pullback.map x s x s' (𝟙 X) g (𝟙 S) (by simp) (by simp [h]))
      (pullback.snd x s) (pullback.snd x s') g := by
  subst h
  refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback x s')
  rw [pullback.lift_fst, Category.comp_id]
  exact IsPullback.of_hasPullback x (g ≫ s')

variable {D : I ⥤ C} (t : ∀ i, D.obj i ⟶ S) (ht : ∀ ⦃i j⦄ (u : i ⟶ j), D.map u ≫ t j = t i)

/-- The base change `i ↦ X ×_S D_i` of a diagram `D` over `S` along `x : X ⟶ S`. -/
@[simps]
noncomputable def pullbackDiagram : I ⥤ C where
  obj i := pullback x (t i)
  map {i j} u := pullback.map x (t i) x (t j) (𝟙 X) (D.map u) (𝟙 S) (by simp) (by simp [ht u])
  map_id i := by simp
  map_comp u v := by
    apply pullback.hom_ext
    · simp [pullback.lift_fst]
    · simp [pullback.lift_snd, pullback.lift_snd_assoc]

/-- The projections `X ×_S D_i ⟶ D_i`. -/
@[simps]
noncomputable def pullbackDiagramSnd : pullbackDiagram x t ht ⟶ D where
  app i := pullback.snd x (t i)
  naturality _ _ _ := pullback.lift_snd _ _ _

/-- The cone `X ×_S c.pt` over `pullbackDiagram x t ht`, for a cone `c` over `D` and a map
`s : c.pt ⟶ S` compatible with `t`. -/
@[simps]
noncomputable def pullbackDiagramCone (c : Cone D) (s : c.pt ⟶ S)
    (hs : ∀ i, c.π.app i ≫ t i = s) : Cone (pullbackDiagram x t ht) where
  pt := pullback x s
  π.app i := pullback.map x s x (t i) (𝟙 X) (c.π.app i) (𝟙 S) (by simp) (by simp [hs])
  π.naturality i j u := by
    refine (Category.id_comp _).trans ?_
    change pullback.map x s x (t j) (𝟙 X) (c.π.app j) (𝟙 S) _ _ =
      pullback.map x s x (t i) (𝟙 X) (c.π.app i) (𝟙 S) _ _ ≫
        pullback.map x (t i) x (t j) (𝟙 X) (D.map u) (𝟙 S) (by simp) (by simp [ht u])
    apply pullback.hom_ext
    · simp [pullback.lift_fst]
    · simp [pullback.lift_snd, pullback.lift_snd_assoc]

/-- The projections of `pullbackDiagramCone` are base changes of those of `c`. -/
theorem isPullback_pullbackDiagramCone (c : Cone D) (s : c.pt ⟶ S)
    (hs : ∀ i, c.π.app i ≫ t i = s) (i : I) :
    IsPullback ((pullbackDiagramCone x t ht c s hs).π.app i) (pullback.snd x s)
      (pullback.snd x (t i)) (c.π.app i) :=
  isPullback_pullback_map x (c.π.app i) (hs i)

/-- The transition maps of `pullbackDiagram` are base changes of those of `D`. -/
theorem isPullback_pullbackDiagram_map {i j : I} (u : i ⟶ j) :
    IsPullback ((pullbackDiagram x t ht).map u) (pullback.snd x (t i)) (pullback.snd x (t j))
      (D.map u) :=
  isPullback_pullback_map x (D.map u) (ht u)

theorem pullbackDiagram_map_fst {i j : I} (u : i ⟶ j) :
    (pullbackDiagram x t ht).map u ≫ pullback.fst x (t j) = pullback.fst x (t i) :=
  (pullback.lift_fst _ _ _).trans (Category.comp_id _)

/-- The structure maps `X ×_S D_i ⟶ X ⟶ S`. -/
@[simps]
noncomputable def pullbackDiagramToBase : pullbackDiagram x t ht ⟶ (Functor.const I).obj S where
  app i := pullback.fst x (t i) ≫ x
  naturality _ _ u := (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ x) (pullbackDiagram_map_fst x t ht u)).trans (Category.comp_id _).symm)

theorem pullbackDiagramCone_π_comp_pullbackDiagramToBase (c : Cone D) (s : c.pt ⟶ S)
    (hs : ∀ i, c.π.app i ≫ t i = s) :
    (pullbackDiagramCone x t ht c s hs).π ≫ pullbackDiagramToBase x t ht =
      (Functor.const I).map (pullback.fst x s ≫ x) := by
  ext i
  exact (pullback.lift_fst_assoc _ _ _ _).trans (by rw [Category.comp_id]; rfl)

/-- Base change along `x : X ⟶ S` preserves limits of connected diagrams over `S`:
`X ×_S lim D_i = lim (X ×_S D_i)`. -/
noncomputable def isLimitPullbackDiagramCone [IsConnected I] (c : Cone D) (hc : IsLimit c)
    (s : c.pt ⟶ S) (hs : ∀ i, c.π.app i ≫ t i = s) :
    IsLimit (pullbackDiagramCone x t ht c s hs) :=
  isLimitOfIsPullbackOfIsConnected (pullbackDiagramSnd x t ht) _ c
    { hom := pullback.snd x s, w _ := (pullback.lift_snd _ _ _).symm }
    (isPullback_pullbackDiagramCone x t ht c s hs) hc

end PullbackDiagram

section FiniteGalois

variable (K L : Type) [Field K] [Field L] [Algebra K L]

/-- The finite Galois subextensions `E` of `L/K`, as a diagram of commutative rings. -/
@[simps]
noncomputable def finiteGaloisDiagram : FiniteGaloisIntermediateField K L ⥤ CommRingCat where
  obj E := CommRingCat.of E
  map h := CommRingCat.ofHom (IntermediateField.inclusion (leOfHom h)).toRingHom

/-- `L` as a cocone over its finite Galois subextensions. -/
@[simps]
noncomputable def finiteGaloisCocone : Cocone (finiteGaloisDiagram K L) where
  pt := CommRingCat.of L
  ι.app E := CommRingCat.ofHom (algebraMap E L)

/-- A Galois extension is the union of its finite Galois subextensions: every element lies in
the normal closure of the field it generates. -/
noncomputable def isColimitFiniteGaloisCocone [IsGalois K L] :
    IsColimit (finiteGaloisCocone K L) := by
  have : ReflectsColimit (finiteGaloisDiagram K L) (forget CommRingCat) :=
    reflectsColimit_of_reflectsIsomorphisms _ _
  refine isColimitOfReflects (forget CommRingCat) (Types.FilteredColimit.isColimitOf' _ _ ?_ ?_)
  · intro (x : L)
    exact ⟨FiniteGaloisIntermediateField.adjoin K {x},
      ⟨x, FiniteGaloisIntermediateField.subset_adjoin K {x} rfl⟩, rfl⟩
  · intro E a b h
    exact ⟨E, 𝟙 E, congrArg _ ((algebraMap E L).injective h)⟩

end FiniteGalois

section Descent

variable {K L : Type} [Field K] [Field L] [Algebra K L]

-- `Foundations/GaloisConjugate.lean` has these as `galoisConj_fst` and `galoisConj_snd`, but it
-- imports far more than this file.
private theorem galoisConj_comp_fst (X : Over (Spec (.of K))) (σ : L ≃ₐ[K] L) :
    galoisConj X σ ≫ pullback.fst X.hom (Spec.map (CommRingCat.ofHom (algebraMap K L))) =
      pullback.fst X.hom (Spec.map (CommRingCat.ofHom (algebraMap K L))) := by
  rw [galoisConj, pullback.lift_fst, Category.comp_id]

private theorem galoisConj_comp_snd (X : Over (Spec (.of K))) (σ : L ≃ₐ[K] L) :
    galoisConj X σ ≫ pullback.snd X.hom (Spec.map (CommRingCat.ofHom (algebraMap K L))) =
      pullback.snd X.hom (Spec.map (CommRingCat.ofHom (algebraMap K L))) ≫
        Spec.map (CommRingCat.ofHom (σ : L →+* L)) := by
  rw [galoisConj, pullback.lift_snd]

variable (F : IntermediateField K L)

/-- `Spec L → Spec K`. -/
local notation "sL" => Spec.map (CommRingCat.ofHom (algebraMap K L))
/-- `Spec F → Spec K`. -/
local notation "sF" => Spec.map (CommRingCat.ofHom (algebraMap K F))
/-- `Spec L → Spec F`. -/
local notation "ιF" => Spec.map (CommRingCat.ofHom (algebraMap F L))

/-- `Spec L → Spec F → Spec K` is `Spec L → Spec K`. -/
theorem spec_map_algebraMap_comp_spec_map : ιF ≫ sF = sL := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]

/-- The projection `X_L → X_F` for an intermediate field `F` of `L/K`. -/
noncomputable def baseChangeIntermediateProj (X : Over (Spec (.of K))) :
    (baseChangeField L X).left ⟶ (baseChangeField F X).left :=
  pullback.map X.hom sL X.hom sF (𝟙 _) ιF (𝟙 _) (by simp)
    (by rw [Category.comp_id, spec_map_algebraMap_comp_spec_map])

theorem baseChangeIntermediateProj_fst (X : Over (Spec (.of K))) :
    baseChangeIntermediateProj F X ≫ pullback.fst X.hom sF = pullback.fst X.hom sL := by
  rw [baseChangeIntermediateProj, pullback.lift_fst, Category.comp_id]

/-- `X_L → X_F` is the base change of `Spec L → Spec F` along `X_F → Spec F`. -/
theorem isPullback_baseChangeIntermediateProj (X : Over (Spec (.of K))) :
    IsPullback (baseChangeIntermediateProj F X) (pullback.snd X.hom sL) (pullback.snd X.hom sF)
      ιF :=
  isPullback_pullback_map X.hom ιF (spec_map_algebraMap_comp_spec_map F)

/-- `X_L → X_F` is flat, surjective and quasi-compact, hence an epimorphism. -/
instance (X : Over (Spec (.of K))) : Epi (baseChangeIntermediateProj F X) := by
  have h := (isPullback_baseChangeIntermediateProj F X).flip
  have : Flat (baseChangeIntermediateProj F X) :=
    MorphismProperty.of_isPullback (P := @Flat) h inferInstance
  have : Surjective (baseChangeIntermediateProj F X) :=
    MorphismProperty.of_isPullback (P := @Surjective) h inferInstance
  have : QuasiCompact (baseChangeIntermediateProj F X) :=
    MorphismProperty.of_isPullback (P := @QuasiCompact) h inferInstance
  infer_instance

/-- `X_L → X_F` intertwines `galoisConj σ'` with `galoisConj σ` when `σ'` restricts to `σ`. -/
theorem galoisConj_comp_baseChangeIntermediateProj [Normal K F] (X : Over (Spec (.of K)))
    {σ : F ≃ₐ[K] F} {σ' : L ≃ₐ[K] L} (h : AlgEquiv.restrictNormalHom F σ' = σ) :
    galoisConj X σ' ≫ baseChangeIntermediateProj F X =
      baseChangeIntermediateProj F X ≫ galoisConj X σ := by
  have hσ : Spec.map (CommRingCat.ofHom (σ' : L →+* L)) ≫ ιF =
      ιF ≫ Spec.map (CommRingCat.ofHom (σ : F →+* F)) := by
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    congr 2
    ext x
    simp [← h, AlgEquiv.restrictNormalHom_apply]
  apply pullback.hom_ext
  · simp only [Category.assoc, baseChangeIntermediateProj, galoisConj, pullback.lift_fst,
      Category.comp_id]
  · simp only [Category.assoc, baseChangeIntermediateProj, galoisConj, pullback.lift_snd,
      pullback.lift_snd_assoc, hσ]

/-- The descent step: let `F` be a finite Galois subextension of `L/K`. A morphism `X_L → Y_L`
over `L` that commutes with `Gal(L/K)` and whose composite with `Y_L → Y` factors through
`X_L → X_F` is the base change of a morphism `X → Y` over `K`. -/
theorem exists_galoisDescent_hom_of_comp_eq [FiniteDimensional K F] [IsGalois K F] [Normal K L]
    (X Y : Over (Spec (.of K))) (f : baseChangeField L X ⟶ baseChangeField L Y)
    (hf : ∀ σ : L ≃ₐ[K] L, galoisConj X σ ≫ f.left = f.left ≫ galoisConj Y σ)
    (g₀ : (baseChangeField F X).left ⟶ Y.left)
    (hg₀ : baseChangeIntermediateProj F X ≫ g₀ = f.left ≫ pullback.fst Y.hom sL)
    (hg₀' : g₀ ≫ Y.hom = pullback.snd X.hom sF ≫ sF) :
    ∃ g : X ⟶ Y, (Over.pullback sL).map g = f := by
  -- the morphism `X_F → Y_F` over `F` given by `g₀`
  let fF : baseChangeField F X ⟶ baseChangeField F Y :=
    Over.homMk (pullback.lift g₀ (pullback.snd X.hom sF) hg₀') (pullback.lift_snd _ _ _)
  have hfF : ∀ σ : F ≃ₐ[K] F, galoisConj X σ ≫ fF.left = fF.left ≫ galoisConj Y σ := by
    intro σ
    obtain ⟨σ', hσ'⟩ := AlgEquiv.restrictNormalHom_surjective L σ
    apply pullback.hom_ext
    · simp only [Category.assoc, fF, Over.homMk_left, pullback.lift_fst, galoisConj_comp_fst]
      rw [← cancel_epi (baseChangeIntermediateProj F X),
        ← reassoc_of% (galoisConj_comp_baseChangeIntermediateProj F X hσ'), hg₀,
        reassoc_of% (hf σ'), galoisConj_comp_fst]
    · simp only [Category.assoc, fF, Over.homMk_left, pullback.lift_snd, galoisConj_comp_snd,
        pullback.lift_snd_assoc]
  obtain ⟨g, hg, -⟩ := existsUnique_galoisDescent_hom X Y fF hfF
  have hfw : f.left ≫ pullback.snd Y.hom sL = pullback.snd X.hom sL := Over.w f
  refine ⟨g, Over.OverMorphism.ext (pullback.hom_ext ?_ ?_)⟩
  · have h1 : pullback.fst X.hom sF ≫ g.left = g₀ := by
      have := congrArg (fun φ ↦ φ.left ≫ pullback.fst Y.hom sF) hg
      simpa [Over.pullback_map_left, pullback.lift_fst, fF] using this
    simp only [Over.pullback_map_left]
    rw [pullback.lift_fst, ← baseChangeIntermediateProj_fst F X, Category.assoc, h1, hg₀]
  · simp only [Over.pullback_map_left]
    rw [pullback.lift_snd, hfw]

end Descent

variable {K L : Type} [Field K] [Field L] [Algebra K L]

/-- `Spec L → Spec K`. -/
local notation "sL" => Spec.map (CommRingCat.ofHom (algebraMap K L))

/-- **Standard result.** Galois descent of morphisms along a Galois extension `L/K`, possibly
infinite: let `X`, `Y` be schemes over `K`, with `X` quasi-compact and quasi-separated and `Y`
locally of finite presentation over `K`. A morphism `f : X_L → Y_L` over `L` that commutes with
the automorphisms `galoisConj σ = id × Spec σ` for all `σ ∈ Gal(L/K)` is the base change of a
morphism `X → Y` over `K`. (It is unique, since `X_L → X` is an epimorphism.)

Proof. Write `L` as the directed union of its finite Galois subextensions `L_λ`. Then
`Spec L = lim Spec L_λ` with affine transition maps, `X_L = lim X_{L_λ}`, and since `X` is
quasi-compact and quasi-separated and `Y` is locally of finite presentation,
`Hom_L(X_L, Y_L) = colim_λ Hom_{L_λ}(X_{L_λ}, Y_{L_λ})` (A. Grothendieck, EGA IV₃, Théorème
8.8.2 (i); Stacks Project, Tag 01ZC). So `f` is the base change of some `f_λ : X_{L_λ} → Y_{L_λ}`.
Every `σ ∈ Gal(L_λ/K)` extends to `Gal(L/K)` because `L/K` is normal, so the conjugate of `f_λ` by
`σ` and `f_λ` have the same base change to `L`. As `X_L → X_{L_λ}` is faithfully flat and
quasi-compact, hence an epimorphism, they are equal. Then `f_λ` descends to `K` by Galois descent
along the finite Galois extension `L_λ/K` (`existsUnique_galoisDescent_hom`; SGA 1, Exposé VIII,
§5; S. Bosch, W. Lütkebohmert and M. Raynaud, *Néron Models*, Springer, 1990, §6.2, Example B).

Searched for a Lean proof in Mathlib (`AlgebraicGeometry.AffineTransitionLimit`,
`AlgebraicGeometry.Sites.Fpqc`), openai/math and TauCeti. Mathlib has all of Tag 01ZC in this
setting: `Scheme.preservesColimit_yoneda` says that `Hom_S(lim D_i, X) = colim Hom_S(D_i, X)` for
a cofiltered diagram of qcqs `S`-schemes `D_i` with affine transition maps and `X` locally of
finite presentation over `S`. TauCeti has the affine case of Galois descent along a possibly
infinite Galois extension: `AlgHom.galoisDescend` (`TauCeti.Algebra.TensorProduct.Galois`)
descends an `L`-algebra map `L ⊗ A → L ⊗ B` that commutes with the Galois action. Neither gives
the statement for schemes: the description of `X_L` as the limit of the `X_{L_λ}` and the descent
of `f_λ` along `L_λ/K` still have to be combined as above. -/
theorem exists_galoisDescent_hom_of_isGalois [IsGalois K L] (X Y : Over (Spec (.of K)))
    [QuasiCompact X.hom] [QuasiSeparated X.hom] [LocallyOfFinitePresentation Y.hom]
    (f : baseChangeField L X ⟶ baseChangeField L Y)
    (hf : ∀ σ : L ≃ₐ[K] L, galoisConj X σ ≫ f.left = f.left ≫ galoisConj Y σ) :
    ∃ g : X ⟶ Y, (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))).map g = f := by
  have : IsConnected (FiniteGaloisIntermediateField K L)ᵒᵖ := IsCofiltered.isConnected _
  -- `Spec L` is the limit of the `Spec E`, for the finite Galois subextensions `E` of `L/K`
  let G := (finiteGaloisDiagram K L).op ⋙ Scheme.Spec
  let cG : Cone G := Scheme.Spec.mapCone (finiteGaloisCocone K L).op
  have hcG : IsLimit cG := isLimitOfPreserves Scheme.Spec (isColimitFiniteGaloisCocone K L).op
  let t (E : (FiniteGaloisIntermediateField K L)ᵒᵖ) : G.obj E ⟶ Spec (.of K) :=
    Spec.map (CommRingCat.ofHom (algebraMap K E.unop))
  have ht ⦃E E' : (FiniteGaloisIntermediateField K L)ᵒᵖ⦄ (u : E ⟶ E') :
      G.map u ≫ t E' = t E := by
    refine (Spec.map_comp _ _).symm.trans (congrArg Spec.map ?_)
    ext x
    exact (IntermediateField.inclusion (leOfHom u.unop)).commutes x
  have hs (E : (FiniteGaloisIntermediateField K L)ᵒᵖ) : cG.π.app E ≫ t E = sL :=
    spec_map_algebraMap_comp_spec_map E.unop.toIntermediateField
  -- so `X_L` is the limit of the `X_E`: a cofiltered limit of qcqs schemes with affine
  -- transition maps
  have (E E' : (FiniteGaloisIntermediateField K L)ᵒᵖ) (u : E ⟶ E') :
      IsAffineHom ((pullbackDiagram X.hom t ht).map u) :=
    MorphismProperty.of_isPullback (P := @IsAffineHom)
      (isPullback_pullbackDiagram_map X.hom t ht u).flip
      (inferInstanceAs (IsAffineHom (Spec.map _)))
  have (E : (FiniteGaloisIntermediateField K L)ᵒᵖ) : IsAffine (G.obj E) :=
    inferInstanceAs (IsAffine (Spec _))
  have (E : (FiniteGaloisIntermediateField K L)ᵒᵖ) :
      CompactSpace ((pullbackDiagram X.hom t ht).obj E) :=
    inferInstanceAs (CompactSpace ↥(pullback X.hom (t E)))
  have (E : (FiniteGaloisIntermediateField K L)ᵒᵖ) :
      QuasiSeparatedSpace ((pullbackDiagram X.hom t ht).obj E) :=
    show QuasiSeparatedSpace ↥(pullback X.hom (t E)) from
      quasiSeparatedSpace_of_quasiSeparated (pullback.snd X.hom (t E))
  -- `X_L → Y_L → Y` factors through some `X_E`, as `Y` is locally of finite presentation
  have hfw : f.left ≫ pullback.snd Y.hom sL = pullback.snd X.hom sL := Over.w f
  have ha : pullback.fst X.hom sL ≫ X.hom = (f.left ≫ pullback.fst Y.hom sL) ≫ Y.hom := by
    rw [Category.assoc, pullback.condition, pullback.condition, reassoc_of% hfw]
  obtain ⟨⟨E⟩, g₀, hg₀, hg₀'⟩ := Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation
    (pullbackDiagram X.hom t ht) (pullbackDiagramToBase X.hom t ht) Y.hom
    (pullbackDiagramCone X.hom t ht cG sL hs) (isLimitPullbackDiagramCone X.hom t ht cG hcG sL hs)
    (f.left ≫ pullback.fst Y.hom sL)
    ((pullbackDiagramCone_π_comp_pullbackDiagramToBase X.hom t ht cG sL hs).trans
      (congrArg _ ha))
  exact exists_galoisDescent_hom_of_comp_eq E.toIntermediateField X Y f hf g₀ hg₀
    (hg₀'.trans pullback.condition)

end SectionConjecture.Standard
