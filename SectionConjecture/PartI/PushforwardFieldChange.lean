import SectionConjecture.Foundations.AbelJacobiBaseChange
import SectionConjecture.Foundations.AbVarProduct
import SectionConjecture.PartI.SplitField.Action

/-!
# Pushforward on Jacobians under a change of field

Ingredients of `SmoothProjCurve.AbelJacobiSystem.symm_toBaseChange_endPointHom_autAction`
(`KummerDeckLocal.lean`; draft §5, splitglobal.tex l.174–183). Let `i : L → L'` be a `K`-algebra
map of fields. A morphism `π'` of curves over `L'` lying over a morphism `π` over `L` (under the
projections `Y_{L'} → Y_L` and `X_{L'} → X_L`) has a pushforward on Jacobians lying over that of
`π`. This is the functoriality of the Albanese map of a curve with respect to extension of the
ground field. It combines the Albanese property over `L'` (J. S. Milne, *Jacobian varieties*, in
*Arithmetic geometry* (Storrs, 1984), Springer, 1986, §6, Proposition 6.1 and the remark following
it) with the compatibility of the Jacobian and its Abel–Jacobi maps with base change (Milne, §1,
where the Jacobian represents `Pic⁰` functorially in the base field), which for a coherent system
of Abel–Jacobi maps is `abelJacobi_baseChange`. For `L = L'` and `i` an automorphism it is
`pushforwardAt_galoisConj`.

* `towerIso_inv_bcFst`: the projection `W_M → W_L` is the first projection of `(W_L)_M ≅ W_M`;
* `AbelianVariety.baseChangeProj`: the projection `A_{L'} → A_L` of an abelian variety;
* `SmoothProjCurve.AbelJacobiSystem.abelJacobi_left_baseChangeProj`: the Abel–Jacobi map at
  `y' ∈ X(L')` lies over the one at `y ∈ X(L)` when `y'` lies over `y`;
* `SmoothProjCurve.AbelJacobiSystem.pushforwardAt_left_baseChangeProj`: the pushforward along
  `π'` over `L'` lies over the pushforward along `π` over `L`;
* `SmoothProjCurve.AbelJacobiSystem.baseChangePointEquiv_pointHom_pushforwardAt`: the same on
  points, read in `J_X(L')`;
* `AV.baseChangePointEquiv_pointHom_avTowerIso`: a point of `(J_k)_Ω` and its image in `J_Ω`
  along `(J_k)_Ω ≅ J_Ω` have the same image in `J(Ω)`.
-/

noncomputable section

namespace SectionConjecture

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.AbelianVariety
open scoped CategoryTheory.MonObj CategoryTheory.Obj

/-! ### The projection along a tower of fields -/

section Tower

variable {K L M : Type} [Field K] [Field L] [Algebra K L] [Field M] [Algebra L M] [Algebra K M]
  [IsScalarTower K L M]

/-- The projection `W_M → W_L` along a `K`-algebra map `i : L → M` inducing the algebra structure
of `M` over `L` is the first projection of the iterated base change `(W_L)_M`, read on
`(W_L)_M ≅ W_M` (`towerIso`). -/
@[reassoc]
theorem towerIso_inv_bcFst (W : Over (Spec (.of K))) (i : L →ₐ[K] M)
    (hi : ∀ x, i x = algebraMap L M x) :
    (towerIso L M W).inv.left ≫ bcFst M ((baseChangeOver K L).obj W) =
      SmoothProjCurve.baseChangeProj W i := by
  have hi' : i.toRingHom = algebraMap L M := RingHom.ext hi
  apply bc_ext (L := L)
  · rw [Category.assoc, towerIso_inv_fst, baseChangeProj_bcFst]
  · rw [Category.assoc, bcFst_hom, ← Category.assoc, Over.w (towerIso L M W).inv,
      baseChangeProj_hom, hi']

end Tower

/-! ### The projection `A_{L'} → A_L` of an abelian variety -/

namespace AbelianVariety

variable {K L L' : Type} [Field K] [Field L] [Algebra K L] [Field L'] [Algebra K L']

/-- The projection `A_{L'} → A_L` of schemes along a `K`-algebra map `i : L → L'`, for an abelian
variety `A` over `K`: `SmoothProjCurve.baseChangeProj` of `A`, typed by `A.baseChange`. -/
def baseChangeProj (A : AbelianVariety K) (i : L →ₐ[K] L') :
    (A.baseChange L').toOver.left ⟶ (A.baseChange L).toOver.left :=
  SmoothProjCurve.baseChangeProj A.toOver i

/-- The projection `A_{L'} → A_L` lies over `A`. -/
@[reassoc (attr := simp)]
theorem baseChangeProj_baseChangeFst (A : AbelianVariety K) (i : L →ₐ[K] L') :
    baseChangeProj A i ≫ SmoothProjCurve.baseChangeFst A L = SmoothProjCurve.baseChangeFst A L' :=
  baseChangeProj_bcFst A.toOver i

/-- The projection `A_{L'} → A_L` lies over `Spec L' → Spec L`. -/
@[reassoc]
theorem baseChangeProj_toOver_hom (A : AbelianVariety K) (i : L →ₐ[K] L') :
    baseChangeProj A i ≫ (A.baseChange L).toOver.hom =
      (A.baseChange L').toOver.hom ≫ Spec.map (CommRingCat.ofHom i.toRingHom) :=
  SectionConjecture.baseChangeProj_hom A.toOver i

/-- The projection `A_{L'} → A_L` along `i`, when `i` induces the algebra structure of `L'` over
`L`, is the first projection of `(A_L)_{L'} ≅ A_{L'}` (`avTowerOver`). -/
@[reassoc]
theorem avTowerOver_inv_baseChangeFst [Algebra L L'] [IsScalarTower K L L'] (A : AbelianVariety K)
    (i : L →ₐ[K] L') (hi : ∀ x, i x = algebraMap L L' x) :
    (avTowerOver L L' A).inv.left ≫ SmoothProjCurve.baseChangeFst (A.baseChange L) L' =
      baseChangeProj A i :=
  towerIso_inv_bcFst A.toOver i hi

/-- The inverse form of `avTowerOver_inv_baseChangeFst`. -/
@[reassoc]
theorem avTowerOver_hom_baseChangeProj [Algebra L L'] [IsScalarTower K L L']
    (A : AbelianVariety K) (i : L →ₐ[K] L') (hi : ∀ x, i x = algebraMap L L' x) :
    (avTowerOver L L' A).hom.left ≫ baseChangeProj A i =
      SmoothProjCurve.baseChangeFst (A.baseChange L) L' := by
  rw [← avTowerOver_inv_baseChangeFst A i hi, ← Category.assoc, ← Over.comp_left,
    Iso.hom_inv_id, Over.id_left, Category.id_comp]

end AbelianVariety

/-! ### Abel–Jacobi maps and pushforward under a change of field -/

namespace SmoothProjCurve.AbelJacobiSystem

variable {K L L' : Type} [Field K] [Field L] [Algebra K L] [Field L'] [Algebra K L']
  {X Y : SmoothProjCurve K}

/-- **The Abel–Jacobi map lies over the Abel–Jacobi map at a point below.** If `y' ∈ X(L')` lies
over `y ∈ X(L)` along a `K`-algebra map `i : L → L'`, the Abel–Jacobi map at `y'` commutes with
the projections `X_{L'} → X_L` and `J_{L'} → J_L`. In `J` this is the coherence
`abelJacobi_baseChange`; over `Spec L` both maps are morphisms of `L`-schemes. -/
@[reassoc]
theorem abelJacobi_left_baseChangeProj (𝒥 : X.AbelJacobiSystem) (i : L →ₐ[K] L')
    (y : X.Point L) (y' : X.Point L')
    (hy : y'.left ≫ baseChangeProj X.toOver i =
      Spec.map (CommRingCat.ofHom i.toRingHom) ≫ y.left) :
    (𝒥.abelJacobi L' y').left ≫ AbelianVariety.baseChangeProj 𝒥.J i =
      baseChangeProj X.toOver i ≫ (𝒥.abelJacobi L y).left := by
  apply av_ext (L := L)
  · rw [Category.assoc, AbelianVariety.baseChangeProj_baseChangeFst, Category.assoc]
    exact (𝒥.abelJacobi_baseChange L L' i y y' hy).symm
  · rw [Category.assoc, AbelianVariety.baseChangeProj_toOver_hom, Over.w_assoc, Category.assoc,
      Over.w (𝒥.abelJacobi L y), SectionConjecture.baseChangeProj_hom]

/-- **Pushforward on Jacobians commutes with extension of the field.** Let `i : L → L'` be a
`K`-algebra map of fields, `π : Y_L → X_L` a morphism over `L` and `π' : Y_{L'} → X_{L'}` one
over `L'` lying over `π` under the projections `Y_{L'} → Y_L` and `X_{L'} → X_L`. Then the
pushforward `π'_* : (J_Y)_{L'} → (J_X)_{L'}` lies over `π_* : (J_Y)_L → (J_X)_L`, at any base
points.

Proof: the base change of `π_*` along `i`, read on `(J_L)_{L'} ≅ J_{L'}` (`avTowerIso`), is a
homomorphism lying over `π_*` (`AbelianVariety.avTowerOver_inv_baseChangeFst`). Composed with the
Abel–Jacobi map of `Y` at the image `y₁` of `y₀`, it lies over `AJ ∘ π_* = π ∘ AJ`
(`abelJacobi_left_baseChangeProj`, `abelJacobi_pushforwardAt`), so it is `π' ∘ AJ` by the
coherence `abelJacobi_baseChange`. By the Albanese property it is `π'_*` (Milne, *Jacobian
varieties*, §6, Proposition 6.1 and the remark following it), after moving the base point to
`y₁` (`pushforwardAt_eq`). -/
theorem pushforwardAt_left_baseChangeProj (𝒥Y : Y.AbelJacobiSystem) (𝒥X : X.AbelJacobiSystem)
    (i : L →ₐ[K] L') (π : Y.baseChange L ⟶ X.baseChange L)
    (π' : Y.baseChange L' ⟶ X.baseChange L')
    (hπ : π'.left ≫ baseChangeProj X.toOver i = baseChangeProj Y.toOver i ≫ π.left)
    (y₀ : Y.Point L) (y₀' : Y.Point L') :
    (Hom.toOverHom (𝒥Y.pushforwardAt 𝒥X L' π' y₀')).left ≫ AbelianVariety.baseChangeProj 𝒥X.J i =
      AbelianVariety.baseChangeProj 𝒥Y.J i ≫
        (Hom.toOverHom (𝒥Y.pushforwardAt 𝒥X L π y₀)).left := by
  -- The base change of `π_*` along `i`, read on `J_{L'}`, lies over `π_*`.
  obtain ⟨g', hg'⟩ : ∃ g' : 𝒥Y.J.baseChange L' ⟶ 𝒥X.J.baseChange L',
      (Hom.toOverHom g').left ≫ AbelianVariety.baseChangeProj 𝒥X.J i =
        AbelianVariety.baseChangeProj 𝒥Y.J i ≫
          (Hom.toOverHom (𝒥Y.pushforwardAt 𝒥X L π y₀)).left := by
    let := i.toAlgebra
    have : IsScalarTower K L L' := .of_algebraMap_eq' i.comp_algebraMap.symm
    refine ⟨(avTowerIso L L' 𝒥Y.J).inv ≫ Hom.baseChange (𝒥Y.pushforwardAt 𝒥X L π y₀) L' ≫
      (avTowerIso L L' 𝒥X.J).hom, ?_⟩
    rw [Hom.toOverHom_comp, Hom.toOverHom_comp, toOverHom_avTowerIso_inv,
      toOverHom_avTowerIso_hom, Over.comp_left, Over.comp_left, Category.assoc, Category.assoc,
      AbelianVariety.avTowerOver_hom_baseChangeProj 𝒥X.J i fun _ ↦ rfl,
      toOverHom_baseChange_fst (K := L) (L := L'), ← Category.assoc,
      AbelianVariety.avTowerOver_inv_baseChangeFst 𝒥Y.J i fun _ ↦ rfl]
  -- `g'` is the pushforward along `π'`, by the Albanese property at the image `y₁` of `y₀`.
  have hy₁ : (extendPoint i y₀).left ≫ baseChangeProj Y.toOver i =
      Spec.map (CommRingCat.ofHom i.toRingHom) ≫ y₀.left :=
    extendPoint_left_baseChangeProj i y₀
  have hy₁π : (extendPoint i y₀ ≫ π').left ≫ baseChangeProj X.toOver i =
      Spec.map (CommRingCat.ofHom i.toRingHom) ≫ (y₀ ≫ π).left := by
    rw [Over.comp_left, Over.comp_left, Category.assoc, hπ, ← Category.assoc, hy₁,
      Category.assoc]
  have hAJ := congrArg Over.Hom.left (𝒥Y.abelJacobi_pushforwardAt 𝒥X L π y₀)
  rw [Over.comp_left, Over.comp_left] at hAJ
  have key : 𝒥Y.pushforwardAt 𝒥X L' π' y₀' = g' := by
    rw [pushforwardAt_eq 𝒥Y 𝒥X L' π' y₀' (extendPoint i y₀)]
    apply (𝒥Y.isAlbanese L' (extendPoint i y₀)).hom_ext
    rw [abelJacobi_pushforwardAt]
    ext1
    apply av_ext (L := L')
    · rw [Over.comp_left, Over.comp_left, Category.assoc, Category.assoc,
        ← 𝒥X.abelJacobi_baseChange L L' i _ _ hy₁π,
        ← AbelianVariety.baseChangeProj_baseChangeFst 𝒥X.J i, reassoc_of% hg',
        abelJacobi_left_baseChangeProj_assoc 𝒥Y i y₀ _ hy₁, reassoc_of% hAJ, reassoc_of% hπ]
    · rw [Over.w, Over.w]
  rw [key]
  exact hg'

end SmoothProjCurve.AbelJacobiSystem

/-! ### Points of a base change -/

namespace AV

variable {K : Type} [Field K]

/-- **A point over `L'` lying over a point over `L`.** Let `i : L → L'` be a `K`-algebra map,
`v ∈ J_L(L)` and `v' ∈ J_{L'}(L')` with `v' = i(v)` in `J(L')`. Then `v'` followed by the
projection `J_{L'} → J_L` is `Spec i : Spec L' → Spec L` followed by `v`: both have image `i(v)`
in `J`, and lie over `Spec i`. -/
theorem toMul_left_baseChangeProj (J : AbelianVariety K) {L L' : Type} [Field L] [Algebra K L]
    [Field L'] [Algebra K L'] (i : L →ₐ[K] L') (v : ((ofTC J).baseChange L).Point L)
    (v' : ((ofTC J).baseChange L').Point L')
    (hv : baseChangePointEquiv (k := L') (ofTC J) L' v' =
      (ofTC J).map i (baseChangePointEquiv (k := L) (ofTC J) L v)) :
    (Additive.toMul v').left ≫ AbelianVariety.baseChangeProj J i =
      (SAV.specMap i).left ≫ (Additive.toMul v).left := by
  apply av_ext (L := L)
  · have h₁ := baseChangePointEquiv_left (k := L') (ofTC J) L' v'
    have h₂ := baseChangePointEquiv_left (k := L) (ofTC J) L v
    rw [hv] at h₁
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg ((Additive.toMul v').left ≫ ·)
      (AbelianVariety.baseChangeProj_baseChangeFst J i)).trans ?_
    refine h₁.symm.trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    exact congrArg ((SAV.specMap i).left ≫ ·) h₂
  · refine (Category.assoc _ _ _).trans ?_
    refine (congrArg ((Additive.toMul v').left ≫ ·)
      (AbelianVariety.baseChangeProj_toOver_hom J i)).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ Spec.map (CommRingCat.ofHom i.toRingHom))
      (Over.w (Additive.toMul v'))).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _)
    refine Eq.trans ?_ (congrArg ((SAV.specMap i).left ≫ ·) (Over.w (Additive.toMul v)).symm)
    rw [specMap_left]
    simp only [SAV.spec, Over.mk_hom, Algebra.algebraMap_self, CommRingCat.ofHom_id,
      Spec.map_id]
    exact (Category.id_comp _).trans (Category.comp_id _).symm

variable {k Ω : Type} [Field k] [Algebra K k] [Field Ω] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

/-- **Points along `(J_k)_Ω ≅ J_Ω`.** The image in `J(Ω)` of a point of `(J_k)_Ω` over `Ω` is the
same whether it is read through `(J_k)_Ω(Ω) ≃ J_k(Ω) ≃ J(Ω)` or carried to `J_Ω` by
`avTowerIso` first: both are its projection to `J` (`avTowerOver_hom_fst`). -/
theorem baseChangePointEquiv_pointHom_avTowerIso (J : AbelianVariety K)
    (w : (((ofTC J).baseChange k).baseChange Ω).Point Ω) :
    baseChangePointEquiv (k := Ω) (ofTC J) Ω
        (AbelianVariety.pointHom (avTowerIso k Ω J).hom Ω w) =
      baseChangePointEquiv (k := k) (ofTC J) Ω
        (baseChangePointEquiv (k := Ω) ((ofTC J).baseChange k) Ω w) := by
  have h : (Hom.toOverHom (avTowerIso k Ω J).hom).left ≫ SmoothProjCurve.baseChangeFst J Ω =
      SmoothProjCurve.baseChangeFst (J.baseChange k) Ω ≫ SmoothProjCurve.baseChangeFst J k := by
    rw [toOverHom_avTowerIso_hom]
    exact avTowerOver_hom_fst J
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  refine (baseChangePointEquiv_left (k := Ω) (ofTC J) Ω _).trans ?_
  refine Eq.trans ?_ (baseChangePointEquiv_left (k := k) (ofTC J) Ω _).symm
  refine Eq.trans ?_
    (congrArg (· ≫ SmoothProjCurve.baseChangeFst J k)
      (baseChangePointEquiv_left (k := Ω) ((ofTC J).baseChange k) Ω w)).symm
  exact (Category.assoc _ _ _).trans
    ((congrArg ((Additive.toMul w).left ≫ ·) h).trans (Category.assoc _ _ _).symm)

end AV

namespace SmoothProjCurve.AbelJacobiSystem

variable {K L L' : Type} [Field K] [Field L] [Algebra K L] [Field L'] [Algebra K L']
  {X Y : SmoothProjCurve K}

/-- **Pushforward on points commutes with extension of the field.** In the situation of
`pushforwardAt_left_baseChangeProj`, let `v ∈ (J_Y)_L(L)` and `v' ∈ (J_Y)_{L'}(L')` have the same
image in `J_Y(L')` along `i`. Then `π'_* v'` and `π_* v` have the same image in `J_X(L')`. -/
theorem baseChangePointEquiv_pointHom_pushforwardAt (𝒥Y : Y.AbelJacobiSystem)
    (𝒥X : X.AbelJacobiSystem) (i : L →ₐ[K] L') (π : Y.baseChange L ⟶ X.baseChange L)
    (π' : Y.baseChange L' ⟶ X.baseChange L')
    (hπ : π'.left ≫ baseChangeProj X.toOver i = baseChangeProj Y.toOver i ≫ π.left)
    (y₀ : Y.Point L) (y₀' : Y.Point L') (v : ((ofTC 𝒥Y.J).baseChange L).Point L)
    (v' : ((ofTC 𝒥Y.J).baseChange L').Point L')
    (hv : AV.baseChangePointEquiv (k := L') (ofTC 𝒥Y.J) L' v' =
      (ofTC 𝒥Y.J).map i (AV.baseChangePointEquiv (k := L) (ofTC 𝒥Y.J) L v)) :
    AV.baseChangePointEquiv (k := L') (ofTC 𝒥X.J) L'
        (AbelianVariety.pointHom (𝒥Y.pushforwardAt 𝒥X L' π' y₀') L' v') =
      (ofTC 𝒥X.J).map i (AV.baseChangePointEquiv (k := L) (ofTC 𝒥X.J) L
        (AbelianVariety.pointHom (𝒥Y.pushforwardAt 𝒥X L π y₀) L v)) := by
  have hA : (Hom.toOverHom (𝒥Y.pushforwardAt 𝒥X L' π' y₀')).left ≫
      SmoothProjCurve.baseChangeFst 𝒥X.J L' = AbelianVariety.baseChangeProj 𝒥Y.J i ≫
        (Hom.toOverHom (𝒥Y.pushforwardAt 𝒥X L π y₀)).left ≫
          SmoothProjCurve.baseChangeFst 𝒥X.J L := by
    rw [← AbelianVariety.baseChangeProj_baseChangeFst 𝒥X.J i,
      reassoc_of% (pushforwardAt_left_baseChangeProj 𝒥Y 𝒥X i π π' hπ y₀ y₀')]
  have hv' := AV.toMul_left_baseChangeProj 𝒥Y.J i v v' hv
  have hL := AV.baseChangePointEquiv_left (k := L') (ofTC 𝒥X.J) L'
    (AbelianVariety.pointHom (𝒥Y.pushforwardAt 𝒥X L' π' y₀') L' v')
  have hR := AV.baseChangePointEquiv_left (k := L) (ofTC 𝒥X.J) L
    (AbelianVariety.pointHom (𝒥Y.pushforwardAt 𝒥X L π y₀) L v)
  have hM : (Additive.toMul ((ofTC 𝒥X.J).map i (AV.baseChangePointEquiv (k := L) (ofTC 𝒥X.J) L
      (AbelianVariety.pointHom (𝒥Y.pushforwardAt 𝒥X L π y₀) L v)))).left =
      (SAV.specMap i).left ≫ (Additive.toMul (AV.baseChangePointEquiv (k := L) (ofTC 𝒥X.J) L
        (AbelianVariety.pointHom (𝒥Y.pushforwardAt 𝒥X L π y₀) L v))).left :=
    rfl
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  rw [hL, hM, hR]
  change ((Additive.toMul v').left ≫ (Hom.toOverHom (𝒥Y.pushforwardAt 𝒥X L' π' y₀')).left) ≫
      SmoothProjCurve.baseChangeFst 𝒥X.J L' = (SAV.specMap i).left ≫ ((Additive.toMul v).left ≫
        (Hom.toOverHom (𝒥Y.pushforwardAt 𝒥X L π y₀)).left) ≫ SmoothProjCurve.baseChangeFst 𝒥X.J L
  calc ((Additive.toMul v').left ≫ (Hom.toOverHom (𝒥Y.pushforwardAt 𝒥X L' π' y₀')).left) ≫
        SmoothProjCurve.baseChangeFst 𝒥X.J L'
      = (Additive.toMul v').left ≫ AbelianVariety.baseChangeProj 𝒥Y.J i ≫
          (Hom.toOverHom (𝒥Y.pushforwardAt 𝒥X L π y₀)).left ≫
            SmoothProjCurve.baseChangeFst 𝒥X.J L :=
        (Category.assoc _ _ _).trans (congrArg ((Additive.toMul v').left ≫ ·) hA)
    _ = ((SAV.specMap i).left ≫ (Additive.toMul v).left) ≫
          (Hom.toOverHom (𝒥Y.pushforwardAt 𝒥X L π y₀)).left ≫
            SmoothProjCurve.baseChangeFst 𝒥X.J L :=
        (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hv')
    _ = (SAV.specMap i).left ≫ ((Additive.toMul v).left ≫
          (Hom.toOverHom (𝒥Y.pushforwardAt 𝒥X L π y₀)).left) ≫
            SmoothProjCurve.baseChangeFst 𝒥X.J L :=
        (Category.assoc _ _ _).trans (congrArg ((SAV.specMap i).left ≫ ·)
          (Category.assoc (Additive.toMul v).left
            (Hom.toOverHom (𝒥Y.pushforwardAt 𝒥X L π y₀)).left
            (SmoothProjCurve.baseChangeFst 𝒥X.J L)).symm)

end SmoothProjCurve.AbelJacobiSystem

end SectionConjecture
