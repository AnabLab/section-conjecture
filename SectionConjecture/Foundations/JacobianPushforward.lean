import Mathlib.AlgebraicGeometry.Sites.Fpqc
import SectionConjecture.Foundations.GaloisDescentEnd
import SectionConjecture.Standard.AlbaneseModel
import SectionConjecture.Standard.TateLogarithms

/-!
# Pushforward on Jacobians over the ground field

Item A4d of the Theorem 5.1 work list (#557, #581), first part. A morphism `π : Y → X` of curves
over `K` induces `π_* : J_Y → J_X` over `K`. Over a field `L/K` where `Y` has a point `y₀`, the
pushforward `pushforwardAt L π_L y₀` of `Foundations/JacobianMaps.lean` is defined. Over a finite
Galois `L` it is fixed by Galois conjugation (`pushforwardAt_galoisConj`, `pushforwardAt_eq`), so
it descends to `K` (`existsUnique_baseChange_eq_of_galoisConj`).

* `exists_galois_point`: over a perfect field, a curve has a point over a finite Galois extension;
* `pushforward 𝒥Y 𝒥X π : 𝒥Y.J ⟶ 𝒥X.J`, with `baseChange_pushforward`: over every field `L/K`
  and at every `y₀ ∈ Y(L)`, `(π_*)_L = pushforwardAt L π_L y₀`. The proof passes to a common
  extension and comes back along `Y_{L'} → Y_L`, an epimorphism since it is flat, surjective and
  quasi-compact (`epi_baseChangeProj`);
* `pushforward_id`, `pushforward_comp`;
* `Hom.pointHom g R`, the map of `R`-points induced by a homomorphism `g` of abelian varieties;
* `tateMap 𝒥Y 𝒥X π p : T_p J_Y(K̄) → T_p J_X(K̄)`, which commutes with the Galois action
  (`tateMap_integralTateRep`).

Uses in the draft: the norm compatibility of the classes `c_n` (§5, eq:metroclasses,
splitglobal.tex l.169–171) and the norms `(π_{nb})_*` (§2, `thm:geonorm`).
-/

noncomputable section

namespace SectionConjecture

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.AbelianVariety
open Standard (galoisConj baseChangeField)
open scoped CategoryTheory.MonObj CategoryTheory.Obj

/-! ### Base change along a field extension is an epimorphism -/

section Epi

/-- The base change of `Spec L' → Spec L` along any morphism is an epimorphism of schemes: it is
flat, surjective and quasi-compact, hence an effective epimorphism (`Sites/Fpqc.lean`). -/
theorem epi_of_isPullback_spec {L L' : Type} [Field L] [Field L'] (φ : L →+* L')
    {P W : Scheme} {fst : P ⟶ W} {snd : P ⟶ Spec (.of L')} {f : W ⟶ Spec (.of L)}
    (h : IsPullback fst snd f (Spec.map (CommRingCat.ofHom φ))) : Epi fst := by
  have hflat : Flat (Spec.map (CommRingCat.ofHom φ)) := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    algebraize [φ]
    exact Module.Flat.of_free
  have hsurj : Surjective (Spec.map (CommRingCat.ofHom φ)) := by
    constructor
    intro x
    obtain ⟨y⟩ : Nonempty (Spec (.of L')) := inferInstance
    exact ⟨y, Subsingleton.elim _ _⟩
  have : Flat fst := MorphismProperty.of_isPullback h.flip hflat
  have : Surjective fst := MorphismProperty.of_isPullback h.flip hsurj
  have : QuasiCompact fst := MorphismProperty.of_isPullback h.flip inferInstance
  infer_instance

variable {K L L' : Type} [Field K] [Field L] [Algebra K L] [Field L'] [Algebra K L']

/-- The projection `W_L → W` is an epimorphism. -/
instance epi_baseChangeFst (W : Over (Spec (.of K))) :
    Epi (pullback.fst W.hom (Spec.map (CommRingCat.ofHom (algebraMap K L)))) :=
  epi_of_isPullback_spec _ (IsPullback.of_hasPullback _ _)

/-- The projection `W_{L'} → W_L` along a `K`-algebra map `L → L'` is a pullback of
`Spec L' → Spec L`. -/
theorem isPullback_baseChangeProj (W : Over (Spec (.of K))) (i : L →ₐ[K] L') :
    IsPullback (SmoothProjCurve.baseChangeProj W i)
      (pullback.snd W.hom (Spec.map (CommRingCat.ofHom (algebraMap K L'))))
      (pullback.snd W.hom (Spec.map (CommRingCat.ofHom (algebraMap K L))))
      (Spec.map (CommRingCat.ofHom i.toRingHom)) := by
  refine IsPullback.of_right ?_ ?_ (IsPullback.of_hasPullback W.hom _)
  · have h : SmoothProjCurve.baseChangeProj W i ≫
        pullback.fst W.hom (Spec.map (CommRingCat.ofHom (algebraMap K L))) =
          pullback.fst W.hom (Spec.map (CommRingCat.ofHom (algebraMap K L'))) := by
      rw [SmoothProjCurve.baseChangeProj, pullback.lift_fst, Category.comp_id]
    have h' : Spec.map (CommRingCat.ofHom i.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap K L)) =
          Spec.map (CommRingCat.ofHom (algebraMap K L')) := by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 2
      exact i.comp_algebraMap
    rw [h, h']
    exact IsPullback.of_hasPullback _ _
  · rw [SmoothProjCurve.baseChangeProj, pullback.lift_snd]

/-- The projection `W_{L'} → W_L` along a `K`-algebra map `L → L'` is an epimorphism. -/
instance epi_baseChangeProj (W : Over (Spec (.of K))) (i : L →ₐ[K] L') :
    Epi (SmoothProjCurve.baseChangeProj W i) :=
  epi_of_isPullback_spec _ (isPullback_baseChangeProj W i)

/-- Base change of homomorphisms of abelian varieties to a field is injective. -/
theorem AbelianVariety.baseChange_injective {A B : AbelianVariety K} {g g' : A ⟶ B}
    (h : Hom.baseChange g L = Hom.baseChange g' L) : g = g' := by
  apply Hom.toOverHom_injective
  ext1
  rw [← cancel_epi (pullback.fst A.toOver.hom (Spec.map (CommRingCat.ofHom (algebraMap K L))))]
  have hg := congrArg (fun f ↦ (toBCHom f).left) h
  simp only [toBCHom_baseChange] at hg
  rw [← pullback_map_left_fst, hg, pullback_map_left_fst]

end Epi

namespace SmoothProjCurve

variable {K L L' : Type} [Field K] [Field L] [Algebra K L] [Field L'] [Algebra K L']

/-! ### Points over an extension -/

/-- The point `y_{L'} ∈ W(L')` over `y ∈ W(L)` along a `K`-algebra map `i : L → L'`. -/
def extendPoint {W : Over (Spec (.of K))} (i : L →ₐ[K] L')
    (y : 𝟙_ (Over (Spec (.of L))) ⟶ (baseChangeOver K L).obj W) :
    𝟙_ (Over (Spec (.of L'))) ⟶ (baseChangeOver K L').obj W :=
  Over.homMk (pullback.lift (Spec.map (CommRingCat.ofHom i.toRingHom) ≫ y.left ≫
      pullback.fst W.hom (Spec.map (CommRingCat.ofHom (algebraMap K L)))) (𝟙 _) (by
    rw [Category.assoc, Category.assoc, pullback.condition, point_left_snd_assoc,
      Category.id_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    exact i.comp_algebraMap)) (pullback.lift_snd _ _ _)

/-- `extendPoint i y` lies over `y`. -/
theorem extendPoint_left_baseChangeProj {W : Over (Spec (.of K))} (i : L →ₐ[K] L')
    (y : 𝟙_ (Over (Spec (.of L))) ⟶ (baseChangeOver K L).obj W) :
    (extendPoint i y).left ≫ baseChangeProj W i =
      Spec.map (CommRingCat.ofHom i.toRingHom) ≫ y.left := by
  change pullback.lift _ _ _ ≫ _ = _
  apply pullback.hom_ext
  · rw [Category.assoc, baseChangeProj, pullback.lift_fst, Category.comp_id, pullback.lift_fst,
      Category.assoc]
  · rw [Category.assoc, baseChangeProj, pullback.lift_snd, pullback.lift_snd_assoc,
      Category.id_comp, Category.assoc, point_left_snd]
    exact (Category.comp_id _).symm

/-- `baseChangeProj` is natural in the scheme. -/
@[reassoc]
theorem baseChangeProj_naturality {W V : Over (Spec (.of K))} (h : W ⟶ V) (i : L →ₐ[K] L') :
    baseChangeProj W i ≫ ((baseChangeOver K L).map h).left =
      ((baseChangeOver K L').map h).left ≫ baseChangeProj V i := by
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, pullback_map_left_fst, baseChangeProj, baseChangeProj,
      pullback.lift_fst_assoc, pullback.lift_fst, Category.comp_id, Category.comp_id,
      pullback_map_left_fst]
  · rw [Category.assoc, Category.assoc, pullback_map_left_snd, baseChangeProj, baseChangeProj,
      pullback.lift_snd, pullback.lift_snd, pullback_map_left_snd_assoc]

/-! ### A point over a finite Galois extension -/

/-- **A curve has a point over a finite Galois extension**, if the ground field is perfect: take
the normal closure of the residue field of a closed point (`exists_finite_point`). -/
theorem exists_galois_point [PerfectField K] (Y : SmoothProjCurve K) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L), FiniteDimensional K L ∧ IsGalois K L ∧
      Nonempty (Y.Point L) := by
  obtain ⟨K', _, _, hfin, ⟨y⟩⟩ := JacobianExistence.exists_finite_point Y
  have : Algebra.IsAlgebraic K K' := Algebra.IsAlgebraic.of_finite K K'
  let e₀ : K' →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  let L := IntermediateField.normalClosure K K' (AlgebraicClosure K)
  let e : K' →ₐ[K] L := e₀.codRestrict L.toSubalgebra
    (fun x ↦ AlgHom.fieldRange_le_normalClosure e₀ ⟨x, rfl⟩)
  have : FiniteDimensional K L := normalClosure.is_finiteDimensional K K' (AlgebraicClosure K)
  refine ⟨L, inferInstance, inferInstance, this, IsGalois.mk, ⟨?_⟩⟩
  let z : SAV.spec K L ⟶ Y.toOver := SAV.specMap e ≫ y
  exact Over.homMk (pullback.lift z.left (𝟙 _) (by rw [Category.id_comp]; exact Over.w z))
    (pullback.lift_snd _ _ _)

namespace AbelJacobiSystem

variable {X Y Z : SmoothProjCurve K} (𝒥Y : Y.AbelJacobiSystem) (𝒥X : X.AbelJacobiSystem)
  (𝒥Z : Z.AbelJacobiSystem)

/-! ### Comparing a homomorphism over `K` with the pushforward at a point -/

/-- Morphisms into `V_L` over `L` are determined by their projections to `V`. -/
theorem hom_ext_baseChangeField_iff {T : Over (Spec (.of L))} {V : Over (Spec (.of K))}
    {f₁ f₂ : T ⟶ baseChangeField L V} :
    f₁ = f₂ ↔ f₁.left ≫ pullback.fst V.hom (Spec.map (CommRingCat.ofHom (algebraMap K L))) =
      f₂.left ≫ pullback.fst V.hom (Spec.map (CommRingCat.ofHom (algebraMap K L))) :=
  ⟨fun h ↦ by rw [h], fun h ↦ by
    ext1
    exact pullback.hom_ext h (by rw [left_snd, left_snd])⟩

/-- The condition that the base change of `g : J_Y → J_X` to `L` is the pushforward along `π_L`
at `y₀`, written in `J_X` (`baseChange_eq_pushforwardAt_iff`). -/
def PushCond (π : Y.toOver ⟶ X.toOver) (g : 𝒥Y.J ⟶ 𝒥X.J) (L : Type) [Field L] [Algebra K L]
    (y₀ : Y.Point L) : Prop :=
  (𝒥Y.abelJacobi L y₀).left ≫ baseChangeFst 𝒥Y.J L ≫ (Hom.toOverHom g).left =
    (baseChangeMap π L).left ≫ (𝒥X.abelJacobi L (y₀ ≫ baseChangeMap π L)).left ≫
      baseChangeFst 𝒥X.J L

theorem baseChange_eq_pushforwardAt_iff (π : Y.toOver ⟶ X.toOver) (g : 𝒥Y.J ⟶ 𝒥X.J)
    (L : Type) [Field L] [Algebra K L] (y₀ : Y.Point L) :
    Hom.baseChange g L = 𝒥Y.pushforwardAt 𝒥X L (baseChangeMap π L) y₀ ↔
      PushCond 𝒥Y 𝒥X π g L y₀ := by
  have key : Hom.baseChange g L = 𝒥Y.pushforwardAt 𝒥X L (baseChangeMap π L) y₀ ↔
      𝒥Y.abelJacobiBC L y₀ ≫ (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))).map
        (Hom.toOverHom g) = baseChangeMap π L ≫ 𝒥X.abelJacobiBC L (y₀ ≫ baseChangeMap π L) := by
    rw [← toBCHom_baseChange, ← abelJacobiBC_pushforwardAt]
    exact ⟨fun h ↦ by rw [h], fun h ↦ (𝒥Y.isAlbanese L y₀).hom_ext h⟩
  rw [key, hom_ext_baseChangeField_iff, PushCond, Over.comp_left, Over.comp_left, Category.assoc,
    Category.assoc, pullback_map_left_fst]
  exact Iff.rfl

/-- `PushCond` is invariant under extension of the field. -/
theorem pushCond_iff_extend (π : Y.toOver ⟶ X.toOver) (g : 𝒥Y.J ⟶ 𝒥X.J) (i : L →ₐ[K] L')
    (y : Y.Point L) :
    PushCond 𝒥Y 𝒥X π g L y ↔ PushCond 𝒥Y 𝒥X π g L' (extendPoint i y) := by
  have hy := extendPoint_left_baseChangeProj i y
  have hY := 𝒥Y.abelJacobi_baseChange L L' i y (extendPoint i y) hy
  have hyπ : (extendPoint i y ≫ baseChangeMap π L').left ≫ baseChangeProj X.toOver i =
      Spec.map (CommRingCat.ofHom i.toRingHom) ≫ (y ≫ baseChangeMap π L).left := by
    rw [Over.comp_left, Over.comp_left, Category.assoc, ← baseChangeProj_naturality,
      ← Category.assoc, hy, Category.assoc]
  have hX := 𝒥X.abelJacobi_baseChange L L' i _ _ hyπ
  have hl : baseChangeProj Y.toOver i ≫ (𝒥Y.abelJacobi L y).left ≫ baseChangeFst 𝒥Y.J L ≫
      (Hom.toOverHom g).left =
        (𝒥Y.abelJacobi L' (extendPoint i y)).left ≫ baseChangeFst 𝒥Y.J L' ≫
          (Hom.toOverHom g).left := by
    rw [← reassoc_of% hY]
  have hr : baseChangeProj Y.toOver i ≫ (baseChangeMap π L).left ≫
      (𝒥X.abelJacobi L (y ≫ baseChangeMap π L)).left ≫ baseChangeFst 𝒥X.J L =
        (baseChangeMap π L').left ≫
          (𝒥X.abelJacobi L' (extendPoint i y ≫ baseChangeMap π L')).left ≫
            baseChangeFst 𝒥X.J L' := by
    rw [baseChangeProj_naturality_assoc, hX]
  rw [PushCond, PushCond, ← hl, ← hr]
  exact ⟨fun h ↦ by rw [h], fun h ↦ (cancel_epi _).mp h⟩

/-! ### The pushforward over `K` -/

/-- **Existence of `π_*` over `K`.** -/
theorem exists_pushforward [PerfectField K] (π : Y.toOver ⟶ X.toOver) :
    ∃ g : 𝒥Y.J ⟶ 𝒥X.J, ∀ (L : Type) [Field L] [Algebra K L] (y₀ : Y.Point L),
      Hom.baseChange g L = 𝒥Y.pushforwardAt 𝒥X L (baseChangeMap π L) y₀ := by
  obtain ⟨L₀, _, _, _, _, ⟨y₁⟩⟩ := exists_galois_point Y
  have hπ : ∀ σ : L₀ ≃ₐ[K] L₀, galoisConjHom σ (baseChangeMap π L₀) = baseChangeMap π L₀ :=
    fun σ ↦ (galoisConjHom_eq_self_iff σ _).mpr (galoisConj_naturality π σ)
  have hf : ∀ σ : L₀ ≃ₐ[K] L₀, galoisConjHomAV σ (𝒥Y.pushforwardAt 𝒥X L₀ (baseChangeMap π L₀) y₁)
      = 𝒥Y.pushforwardAt 𝒥X L₀ (baseChangeMap π L₀) y₁ := fun σ ↦ by
    rw [pushforwardAt_galoisConj, hπ]
    exact pushforwardAt_eq _ _ _ _ _ _
  obtain ⟨g, hg, -⟩ := existsUnique_baseChange_eq_of_galoisConj _ hf
  refine ⟨g, fun L _ _ y₀ ↦ ?_⟩
  let i : L →ₐ[K] AlgebraicClosure L := IsScalarTower.toAlgHom K L (AlgebraicClosure L)
  have : Algebra.IsAlgebraic K L₀ := Algebra.IsAlgebraic.of_finite K L₀
  let j : L₀ →ₐ[K] AlgebraicClosure L := IsAlgClosed.lift
  have h₁ : PushCond 𝒥Y 𝒥X π g L₀ y₁ := (baseChange_eq_pushforwardAt_iff 𝒥Y 𝒥X π g L₀ y₁).mp hg
  have h₂ := (pushCond_iff_extend 𝒥Y 𝒥X π g j y₁).mp h₁
  have h₃ : PushCond 𝒥Y 𝒥X π g (AlgebraicClosure L) (extendPoint i y₀) := by
    rw [← baseChange_eq_pushforwardAt_iff] at h₂ ⊢
    rw [h₂]
    exact pushforwardAt_eq _ _ _ _ _ _
  exact (baseChange_eq_pushforwardAt_iff 𝒥Y 𝒥X π g L y₀).mpr
    ((pushCond_iff_extend 𝒥Y 𝒥X π g i y₀).mpr h₃)

/-- **Pushforward on Jacobians over `K`.** For a morphism `π : Y → X` of curves over `K`, the
homomorphism `π_* : J_Y → J_X` whose base change to every field `L/K` is the pushforward
`pushforwardAt L π_L y₀` at any `y₀ ∈ Y(L)` (`baseChange_pushforward`). -/
def pushforward [PerfectField K] (π : Y.toOver ⟶ X.toOver) : 𝒥Y.J ⟶ 𝒥X.J :=
  (exists_pushforward 𝒥Y 𝒥X π).choose

/-- **The base change of `π_*`** to a field `L/K` with a point `y₀` is the pushforward at `y₀`. -/
theorem baseChange_pushforward [PerfectField K] (π : Y.toOver ⟶ X.toOver) (L : Type) [Field L]
    [Algebra K L] (y₀ : Y.Point L) :
    Hom.baseChange (𝒥Y.pushforward 𝒥X π) L = 𝒥Y.pushforwardAt 𝒥X L (baseChangeMap π L) y₀ :=
  (exists_pushforward 𝒥Y 𝒥X π).choose_spec L y₀

/-- `π_*` factors `Y_L → X_L → (J_X)_L` through the Abel–Jacobi map of `Y` at `y₀`. -/
@[reassoc]
theorem abelJacobi_pushforward [PerfectField K] (π : Y.toOver ⟶ X.toOver) (L : Type) [Field L]
    [Algebra K L] (y₀ : Y.Point L) :
    𝒥Y.abelJacobi L y₀ ≫ Hom.toOverHom (Hom.baseChange (𝒥Y.pushforward 𝒥X π) L) =
      baseChangeMap π L ≫ 𝒥X.abelJacobi L (y₀ ≫ baseChangeMap π L) := by
  rw [baseChange_pushforward 𝒥Y 𝒥X π L y₀]
  exact abelJacobi_pushforwardAt 𝒥Y 𝒥X L _ y₀

@[simp]
theorem pushforward_id [PerfectField K] : 𝒥Y.pushforward 𝒥Y (𝟙 Y.toOver) = 𝟙 𝒥Y.J := by
  obtain ⟨L, _, _, _, _, ⟨y₀⟩⟩ := exists_galois_point Y
  apply AbelianVariety.baseChange_injective (L := L)
  rw [baseChange_pushforward 𝒥Y 𝒥Y _ L y₀, Hom.baseChange_id, baseChangeMap_id,
    pushforwardAt_id]

theorem pushforward_comp [PerfectField K] (π : Y.toOver ⟶ X.toOver) (ρ : X.toOver ⟶ Z.toOver) :
    𝒥Y.pushforward 𝒥Z (π ≫ ρ) = 𝒥Y.pushforward 𝒥X π ≫ 𝒥X.pushforward 𝒥Z ρ := by
  obtain ⟨L, _, _, _, _, ⟨y₀⟩⟩ := exists_galois_point Y
  apply AbelianVariety.baseChange_injective (L := L)
  rw [Hom.baseChange_comp, baseChange_pushforward 𝒥Y 𝒥Z _ L y₀,
    baseChange_pushforward 𝒥Y 𝒥X π L y₀,
    baseChange_pushforward 𝒥X 𝒥Z ρ L (y₀ ≫ baseChangeMap π L), baseChangeMap_comp,
    pushforwardAt_comp]

end AbelJacobiSystem

end SmoothProjCurve

/-! ### Points and Tate modules -/

namespace AbelianVariety

variable {K : Type} [Field K] {A B C : AbelianVariety K}

/-- The map `P ↦ P ≫ g` of `R`-points induced by a homomorphism `g : A → B` of abelian
varieties. -/
def pointHom (g : A ⟶ B) (R : Type) [CommRing R] [Algebra K R] :
    (ofTC A).Point R →+ (ofTC B).Point R where
  toFun P := Additive.ofMul (Additive.toMul P ≫ Hom.toOverHom g)
  map_zero' := MonObj.one_comp (M := A.toOver) (Hom.toOverHom g)
  map_add' P Q := MonObj.mul_comp (M := A.toOver) (Additive.toMul P) (Additive.toMul Q)
    (Hom.toOverHom g)

theorem pointHom_apply (g : A ⟶ B) (R : Type) [CommRing R] [Algebra K R]
    (P : (ofTC A).Point R) :
    Additive.toMul (pointHom g R P) = Additive.toMul P ≫ Hom.toOverHom g :=
  rfl

@[simp]
theorem pointHom_id (R : Type) [CommRing R] [Algebra K R] :
    pointHom (𝟙 A) R = AddMonoidHom.id _ := by
  ext P
  change Additive.toMul P ≫ Hom.toOverHom (𝟙 A) = Additive.toMul P
  rw [Hom.toOverHom_id]
  exact Category.comp_id _

theorem pointHom_comp (g : A ⟶ B) (h : B ⟶ C) (R : Type) [CommRing R] [Algebra K R] :
    pointHom (g ≫ h) R = (pointHom h R).comp (pointHom g R) := by
  ext P
  change Additive.toMul P ≫ Hom.toOverHom (g ≫ h) =
    (Additive.toMul P ≫ Hom.toOverHom g) ≫ Hom.toOverHom h
  rw [Hom.toOverHom_comp]
  exact (Category.assoc _ _ _).symm

/-- `pointHom` commutes with the maps of points induced by algebra maps. -/
theorem pointHom_map (g : A ⟶ B) {R S : Type} [CommRing R] [Algebra K R] [CommRing S]
    [Algebra K S] (f : R →ₐ[K] S) (P : (ofTC A).Point R) :
    pointHom g S ((ofTC A).map f P) = (ofTC B).map f (pointHom g R P) := by
  change (SAV.specMap f ≫ Additive.toMul P) ≫ Hom.toOverHom g =
    SAV.specMap f ≫ Additive.toMul P ≫ Hom.toOverHom g
  exact Category.assoc _ _ _

variable (p : ℕ) [Fact p.Prime]

/-- The map of `p`-adic Tate modules over `K̄` induced by a homomorphism of abelian varieties. -/
def tateHom (g : A ⟶ B) :
    TauCeti.TateModule p ((ofTC A).Point (AlgebraicClosure K)) →ₗ[ℤ_[p]]
      TauCeti.TateModule p ((ofTC B).Point (AlgebraicClosure K)) :=
  TauCeti.TateModule.mapLinearMap (pointHom g (AlgebraicClosure K))

/-- **The map of Tate modules is Galois equivariant.** -/
theorem tateHom_integralTateRep (g : A ⟶ B) (σ : Gal(AlgebraicClosure K / K)) :
    tateHom p g ∘ₗ Standard.integralTateRep (ofTC A) p σ =
      Standard.integralTateRep (ofTC B) p σ ∘ₗ tateHom p g := by
  apply LinearMap.ext
  intro x
  change TauCeti.TateModule.map (pointHom g _)
      (TauCeti.TateModule.map ((ofTC A).map σ.toAlgHom) x) =
    TauCeti.TateModule.map ((ofTC B).map σ.toAlgHom) (TauCeti.TateModule.map (pointHom g _) x)
  rw [← AddMonoidHom.comp_apply (TauCeti.TateModule.map _) (TauCeti.TateModule.map _),
    ← AddMonoidHom.comp_apply (TauCeti.TateModule.map _) (TauCeti.TateModule.map _),
    ← TauCeti.TateModule.map_comp, ← TauCeti.TateModule.map_comp]
  exact congrArg (fun f ↦ TauCeti.TateModule.map f x)
    (AddMonoidHom.ext fun P ↦ pointHom_map g _ P)

end AbelianVariety

namespace SmoothProjCurve.AbelJacobiSystem

variable {K : Type} [Field K] {X Y : SmoothProjCurve K} (𝒥Y : Y.AbelJacobiSystem)
  (𝒥X : X.AbelJacobiSystem)

/-- **The map `T_p J_Y(K̄) → T_p J_X(K̄)` induced by `π_*`.** -/
abbrev tateMap [PerfectField K] (π : Y.toOver ⟶ X.toOver) (p : ℕ) [Fact p.Prime] :
    TauCeti.TateModule p ((ofTC 𝒥Y.J).Point (AlgebraicClosure K)) →ₗ[ℤ_[p]]
      TauCeti.TateModule p ((ofTC 𝒥X.J).Point (AlgebraicClosure K)) :=
  AbelianVariety.tateHom p (𝒥Y.pushforward 𝒥X π)

/-- `tateMap` commutes with the Galois action on Tate modules. -/
theorem tateMap_integralTateRep [PerfectField K] (π : Y.toOver ⟶ X.toOver) (p : ℕ)
    [Fact p.Prime] (σ : Gal(AlgebraicClosure K / K)) :
    𝒥Y.tateMap 𝒥X π p ∘ₗ Standard.integralTateRep (ofTC 𝒥Y.J) p σ =
      Standard.integralTateRep (ofTC 𝒥X.J) p σ ∘ₗ 𝒥Y.tateMap 𝒥X π p :=
  AbelianVariety.tateHom_integralTateRep p _ σ

end SmoothProjCurve.AbelJacobiSystem

end SectionConjecture
