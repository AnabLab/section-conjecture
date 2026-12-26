import SectionConjecture.PartI.DeckGalois
import SectionConjecture.PartI.LocalCoverQuotient
import SectionConjecture.PartI.LocalGoodModels
import SectionConjecture.PartI.MetroLocal

/-!
# Lifts of the deck transformations of `C_{n,K̄}` to `(C_{n,k})_Ω`

Ingredients of `CoverTower.deck_baseChange_comp_eq_translateT` (PartI/KummerDeckLocal.lean;
draft §5, splitglobal.tex l.15–20). Fix fields `K ⊆ k ⊆ Ω` and a `K`-embedding `e : K̄ → Ω`,
and let `σ'` be an automorphism of `(C_{n,k})_Ω` lying over the deck transformation `τ_n(t)` of
`C_{n,K̄}` along `e`. A map `u : (C_{n,k})_Ω → J_k` with `p^n u = AJ_z ∘ π_n` changes under `σ'`
by the image `t'` of `t`.

* `toJacOverTower`: a morphism `Y → J_k` over `k`, for `Y` over `Ω`, as the morphism `Y → J` over
  `K` with the same underlying map to `J`; it is multiplicative and injective.
* `towerProj`: the projection `(Y_k)_Ω ≅ Y_Ω → Y_{K̄}` along `e`, as a morphism over `K`. It
  carries `σ'` to `τ_n(t)` (`map_comp_towerProj`).
* `map_comp_eq_of_pow_eq_toSpecOver_comp`: rigidity. A map from an integral scheme over an
  algebraically closed field to an abelian variety whose `N`-th multiple is constant is invariant
  under every endomorphism of the source (SGA 1, Exp. I, Cor. 5.4).
* `CoverTower.map_comp_projΩ_π`: `σ'` lies over `X_k` (`CoverTower.τ_π`).
* `CoverTower.map_comp_eq_mul_pointMorph`: `u ∘ σ' = u + t'`. Read in `J`, `p^n u` and the
  `p^n`-th multiple `AJ_{x₀} ∘ π_n` of `φ_n` differ by a constant (`abelJacobi_translate`), so
  `u - φ_n` is invariant under `σ'`, and `φ_n ∘ σ' = φ_n + t` (`CoverTower.τ_φ`).
-/

noncomputable section

namespace SectionConjecture

open CategoryTheory Limits AlgebraicGeometry TauCeti LocalCover MonoidalCategory
  CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.AbelianVariety
open scoped CategoryTheory.MonObj CategoryTheory.Obj

section Tower

variable {K : Type} [Field K] {k : Type} [Field k] [Algebra K k] {Ω : Type} [Field Ω]
  [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω]

variable (k Ω) in
/-- The projection `(W_k)_Ω → W_k`, read on `(W_k)_Ω ≅ W_Ω`, is the projection along
`k → Ω`. -/
@[reassoc]
theorem towerIso_hom_baseChangeProj (W : Over (Spec (.of K))) :
    (towerIso k Ω W).hom.left ≫
        SmoothProjCurve.baseChangeProj W (IsScalarTower.toAlgHom K k Ω) =
      bcFst Ω ((baseChangeOver K k).obj W) := by
  apply bc_ext (L := k)
  · rw [Category.assoc, baseChangeProj_bcFst, towerIso_hom_fst]
  · rw [Category.assoc, baseChangeProj_hom, ← Category.assoc, towerIso_hom_hom]
    exact (pullback.condition (f := ((baseChangeOver K k).obj W).hom)
      (g := Spec.map (CommRingCat.ofHom (algebraMap k Ω)))).symm

/-- Base change along the identity of `k`: the isomorphism `(X_k)_k ≅ X_k` of `curveSelfIso` is
`curveTowerIso k k`. -/
theorem curveSelfIso_hom_eq (X : SmoothProjCurve K) :
    (curveSelfIso (X := X.baseChangeCurve k)).hom =
      (SmoothProjCurve.curveTowerIso k k X).hom := by
  ext1
  apply bc_ext (L := k)
  · rw [SmoothProjCurve.curveTowerIso, towerIso_hom_fst]
    rfl
  · exact (Over.w (curveSelfIso (X := X.baseChangeCurve k)).hom).trans
      (Over.w (SmoothProjCurve.curveTowerIso k k X).hom).symm

/-- The inverse of `curveSelfIso`, followed by `curveTowerIso k k`, is the identity. -/
@[reassoc]
theorem curveSelfIso_inv_left_curveTowerIso_hom_left (X : SmoothProjCurve K) :
    (curveSelfIso (X := X.baseChangeCurve k)).inv.left ≫
      (SmoothProjCurve.curveTowerIso k k X).hom.left = 𝟙 _ := by
  rw [← curveSelfIso_hom_eq, ← Over.comp_left, Iso.inv_hom_id, Over.id_left]

/-- The Abel–Jacobi map of `X_k` over `k` at `z`, projected to `J`, is the Abel–Jacobi map of
`X` over `k` at the image of `z` in `X_k`. -/
@[reassoc]
theorem baseChange_abelJacobi_left_fst {X : SmoothProjCurve K} (𝒥 : X.AbelJacobiSystem)
    (z : (X.baseChangeCurve k).Point k) :
    ((𝒥.baseChange k).abelJacobi k z).left ≫
        SmoothProjCurve.baseChangeFst (𝒥.baseChange k).J k ≫
          SmoothProjCurve.baseChangeFst 𝒥.J k =
      (SmoothProjCurve.curveTowerIso k k X).hom.left ≫
        (𝒥.abelJacobi k (z ≫ (SmoothProjCurve.curveTowerIso k k X).hom)).left ≫
          SmoothProjCurve.baseChangeFst 𝒥.J k := by
  rw [SmoothProjCurve.AbelJacobiSystem.baseChange_abelJacobi]
  simp only [SmoothProjCurve.AbelJacobiSystem.baseChangeAbelJacobi, Over.comp_left,
    toOverHom_avTowerIso_inv]
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (avTowerOver_inv_fst (L := k) (M := k) 𝒥.J))))

end Tower

section Coordinate

variable {K : Type} [Field K] {k : Type} [Field k] [Algebra K k] {Ω : Type} [Field Ω]
  [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω]

local notation "sk" => Spec.map (CommRingCat.ofHom (algebraMap K k))
local notation "skk" => Spec.map (CommRingCat.ofHom (algebraMap k k))
local notation "sΩ" => Spec.map (CommRingCat.ofHom (algebraMap k Ω))
local notation "sKΩ" => Spec.map (CommRingCat.ofHom (algebraMap K Ω))

variable (k) in
/-- A scheme `Y` over `Ω`, viewed over `K` directly, maps by the identity to `Y` viewed over `K`
through `k` and the identity of `k`. -/
def towerOver (Y : Over (Spec (.of Ω))) :
    (Over.map sKΩ).obj Y ⟶ (Over.map sk).obj ((Over.map skk).obj ((Over.map sΩ).obj Y)) :=
  Over.homMk (𝟙 _) (by
    change 𝟙 _ ≫ ((Y.hom ≫ sΩ) ≫ skk) ≫ sk = Y.hom ≫ sKΩ
    rw [spec_algebraMap_self, Category.comp_id, Category.id_comp, Category.assoc,
      spec_tower K k Ω])

/-- The underlying morphism of `towerOver` is the identity. -/
theorem towerOver_left_comp (Y : Over (Spec (.of Ω))) {Z : Scheme}
    (g : ((Over.map sk).obj ((Over.map skk).obj ((Over.map sΩ).obj Y))).left ⟶ Z) :
    (towerOver (K := K) k Y).left ≫ g = g :=
  Category.id_comp _

variable {X : SmoothProjCurve K} (𝒥 : X.AbelJacobiSystem)

/-- **The coordinate in `J`** of a morphism `a : Y → (J_k)_k` over `k`, for `Y` over `Ω`: the
morphism `Y → J` over `K` with the same underlying map to `J` (`toJacOverTower_left`). It is
multiplicative and injective. -/
def toJacOverTower {Y : Over (Spec (.of Ω))}
    (a : (Over.map sΩ).obj Y ⟶ (jac (𝒥.baseChange k) k).toOver) :
    (Over.map sKΩ).obj Y ⟶ 𝒥.J.toOver :=
  towerOver k Y ≫ toJacOver 𝒥 (toJacOver (𝒥.baseChange k) a)

/-- `toJacOverTower a` is `a` followed by the projections `(J_k)_k → J_k → J`. -/
theorem toJacOverTower_left {Y : Over (Spec (.of Ω))}
    (a : (Over.map sΩ).obj Y ⟶ (jac (𝒥.baseChange k) k).toOver) :
    (toJacOverTower 𝒥 a).left = a.left ≫ SmoothProjCurve.baseChangeFst (𝒥.baseChange k).J k ≫
      SmoothProjCurve.baseChangeFst 𝒥.J k := by
  have h : (toJacOver 𝒥 (toJacOver (𝒥.baseChange k) a)).left =
      (toJacOver (𝒥.baseChange k) a).left ≫ SmoothProjCurve.baseChangeFst 𝒥.J k :=
    toJacOver_left 𝒥 _
  rw [toJacOverTower, Over.comp_left, towerOver_left_comp, h, toJacOver_left]
  exact Category.assoc _ _ _

/-- `toJacOverTower` is multiplicative. -/
theorem toJacOverTower_mul {Y : Over (Spec (.of Ω))}
    (a b : (Over.map sΩ).obj Y ⟶ (jac (𝒥.baseChange k) k).toOver) :
    toJacOverTower 𝒥 (a * b) = toJacOverTower 𝒥 a * toJacOverTower 𝒥 b := by
  have h := toJacOver_mul 𝒥 (toJacOver (𝒥.baseChange k) a) (toJacOver (𝒥.baseChange k) b)
  rw [toJacOverTower, toJacOverTower, toJacOverTower, toJacOver_mul, ← MonObj.comp_mul]
  exact congrArg _ h

/-- `toJacOverTower` commutes with powers. -/
theorem toJacOverTower_pow {Y : Over (Spec (.of Ω))}
    (a : (Over.map sΩ).obj Y ⟶ (jac (𝒥.baseChange k) k).toOver) (N : ℕ) :
    toJacOverTower 𝒥 (a ^ N) = toJacOverTower 𝒥 a ^ N := by
  have h := toJacOver_pow 𝒥 (toJacOver (𝒥.baseChange k) a) N
  rw [toJacOverTower, toJacOverTower, toJacOver_pow, ← MonObj.comp_pow]
  exact congrArg _ h

/-- `toJacOverTower` is natural in the source. -/
theorem toJacOverTower_comp {Y Y' : Over (Spec (.of Ω))} (g : Y' ⟶ Y)
    (a : (Over.map sΩ).obj Y ⟶ (jac (𝒥.baseChange k) k).toOver) :
    toJacOverTower 𝒥 ((Over.map sΩ).map g ≫ a) =
      (Over.map sKΩ).map g ≫ toJacOverTower 𝒥 a := by
  ext1
  rw [toJacOverTower_left, Over.comp_left, Over.comp_left, toJacOverTower_left,
    Over.map_map_left, Over.map_map_left, Category.assoc]

/-- `toJacOverTower` is injective. -/
theorem toJacOverTower_injective {Y : Over (Spec (.of Ω))} :
    Function.Injective
      (toJacOverTower 𝒥 : ((Over.map sΩ).obj Y ⟶ (jac (𝒥.baseChange k) k).toOver) → _) := by
  intro a b h
  have h' := congrArg Over.Hom.left h
  rw [toJacOverTower, toJacOverTower, Over.comp_left, Over.comp_left, towerOver_left_comp,
    towerOver_left_comp] at h'
  exact ((Over.mapPullbackAdj _).homEquiv _ _).symm.injective
    (((Over.mapPullbackAdj _).homEquiv _ _).symm.injective (Over.OverMorphism.ext h'))

end Coordinate

section Rigidity

variable {K : Type} [Field K] {L : Type} [Field L] [Algebra K L]

local notation "sL" => Spec.map (CommRingCat.ofHom (algebraMap K L))

/-- **Rigidity for maps to an abelian variety.** Let `L ⊇ K` be algebraically closed, with `K` of
characteristic `0`, let `Y` be an integral scheme over `L`, and let `h : Y → A` be a morphism over
`K` to an abelian variety `A` over `K` whose `N`-th multiple is constant, for some `N > 0`. Then
`h` is invariant under every endomorphism `g` of `Y` over `L`: `h` maps `Y` into a fibre of the
étale separated map `[N]`, so it is constant (SGA 1, Exp. I, Cor. 5.4).

Proof. Write the constant as `N b` (`SAV.PowAPI.surj`); then `h - b` is killed by `N`, so it is
constant (`eq_toSpecOver_comp_of_pow_eq_one`), and so is `h`. -/
theorem map_comp_eq_of_pow_eq_toSpecOver_comp [CharZero K] [IsAlgClosed L]
    (A : AbelianVariety K) {Y : Over (Spec (.of L))} [IsIntegral Y.left] {N : ℕ} (hN : 0 < N)
    (h : (Over.map sL).obj Y ⟶ A.toOver) (a : SAV.spec K L ⟶ A.toOver)
    (hh : h ^ N = toSpecOver Y ≫ a) (g : Y ⟶ Y) : (Over.map sL).map g ≫ h = h := by
  obtain ⟨b, hb⟩ := SAV.PowAPI.surj (ofTC A) L hN (Additive.ofMul a : (ofTC A).Point L)
  let b' : SAV.spec K L ⟶ A.toOver :=
    Additive.toMul (show Additive (SAV.spec K L ⟶ A.toOver) from b)
  have hb' : b' ^ N = a := congrArg Additive.toMul hb
  obtain ⟨d, hd⟩ := eq_toSpecOver_comp_of_pow_eq_one A hN (h / (toSpecOver Y ≫ b')) (by
    rw [div_pow, ← MonObj.comp_pow, hb', hh, div_self'])
  rw [div_eq_iff_eq_mul] at hd
  rw [hd, ← MonObj.comp_mul, map_toSpecOver_assoc]

end Rigidity

section TowerProj

variable {K : Type} [Field K] {k : Type} [Field k] [Algebra K k] {Ω : Type} [Field Ω]
  [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] {L : Type} [Field L] [Algebra K L]

local notation "sL" => Spec.map (CommRingCat.ofHom (algebraMap K L))
local notation "sKΩ" => Spec.map (CommRingCat.ofHom (algebraMap K Ω))

variable (k) in
/-- The projection `(Y_k)_Ω ≅ Y_Ω → Y_L` along a `K`-embedding `e : L → Ω`, as a morphism over
`K`. -/
def towerProj (Y : SmoothProjCurve K) (e : L →ₐ[K] Ω) :
    (Over.map sKΩ).obj ((Y.baseChangeCurve k).baseChange Ω) ⟶
      (Over.map sL).obj (Y.baseChange L) :=
  Over.homMk ((SmoothProjCurve.curveTowerIso k Ω Y).hom.left ≫
      SmoothProjCurve.baseChangeProj Y.toOver e) (by
    change ((SmoothProjCurve.curveTowerIso k Ω Y).hom.left ≫
      SmoothProjCurve.baseChangeProj Y.toOver e) ≫ (Y.baseChange L).hom ≫ sL =
        ((Y.baseChangeCurve k).baseChange Ω).hom ≫ sKΩ
    rw [Category.assoc, baseChangeProj_hom_assoc, spec_algHom_comp, ← Category.assoc,
      Over.w (SmoothProjCurve.curveTowerIso k Ω Y).hom])

/-- The underlying morphism of `towerProj`. -/
theorem towerProj_left (Y : SmoothProjCurve K) (e : L →ₐ[K] Ω) :
    (towerProj k Y e).left = (SmoothProjCurve.curveTowerIso k Ω Y).hom.left ≫
      SmoothProjCurve.baseChangeProj Y.toOver e :=
  Over.homMk_left _ _

/-- `towerProj` lies over `Spec Ω → Spec L`. -/
@[reassoc]
theorem towerProj_toSpecOver (Y : SmoothProjCurve K) (e : L →ₐ[K] Ω) :
    towerProj k Y e ≫ toSpecOver (Y.baseChange L) =
      toSpecOver ((Y.baseChangeCurve k).baseChange Ω) ≫ SAV.specMap e := by
  ext1
  rw [Over.comp_left, towerProj_left, Category.assoc]
  change _ ≫ SmoothProjCurve.baseChangeProj Y.toOver e ≫ (Y.baseChange L).hom =
    ((Y.baseChangeCurve k).baseChange Ω).hom ≫ Spec.map (CommRingCat.ofHom e.toRingHom)
  rw [baseChangeProj_hom, ← Category.assoc, Over.w (SmoothProjCurve.curveTowerIso k Ω Y).hom]

/-- `towerProj` lies over `Y`. -/
@[reassoc]
theorem towerProj_left_bcFst (Y : SmoothProjCurve K) (e : L →ₐ[K] Ω) :
    (towerProj k Y e).left ≫ bcFst L Y.toOver =
      bcFst Ω (Y.baseChange k) ≫ bcFst k Y.toOver := by
  rw [towerProj_left, Category.assoc, baseChangeProj_bcFst, SmoothProjCurve.curveTowerIso,
    towerIso_hom_fst]

/-- An automorphism `σ'` of `(Y_k)_Ω` lying over `σ` on `Y_L` commutes with `towerProj`. -/
theorem map_comp_towerProj (Y : SmoothProjCurve K) (e : L →ₐ[K] Ω)
    {σ' : (Y.baseChangeCurve k).baseChange Ω ⟶ (Y.baseChangeCurve k).baseChange Ω}
    {σ : Y.baseChange L ⟶ Y.baseChange L}
    (hσ : σ'.left ≫ (SmoothProjCurve.curveTowerIso k Ω Y).hom.left ≫
        SmoothProjCurve.baseChangeProj Y.toOver e =
      (SmoothProjCurve.curveTowerIso k Ω Y).hom.left ≫
        SmoothProjCurve.baseChangeProj Y.toOver e ≫ σ.left) :
    (Over.map sKΩ).map σ' ≫ towerProj k Y e = towerProj k Y e ≫ (Over.map sL).map σ := by
  ext1
  rw [Over.comp_left, Over.comp_left, Over.map_map_left, Over.map_map_left, towerProj_left,
    Category.assoc, hσ]

end TowerProj

section AbelJacobi

variable {K : Type} [Field K] {L L' : Type} [Field L] [Algebra K L] [Field L'] [Algebra K L']

/-- Along `i : L → L'`, the projection `Y_{L'} → Y_L` carries `AJ_y ∘ π`, viewed in `J`, to the
Abel–Jacobi map at the image of `y` (`abelJacobi_baseChange`). -/
theorem baseChangeProj_toJacOver_abelJacobi {X Y : SmoothProjCurve K} (𝒥 : X.AbelJacobiSystem)
    (π : Y.toOver ⟶ X.toOver) (i : L →ₐ[K] L') (y : X.Point L) :
    SmoothProjCurve.baseChangeProj Y.toOver i ≫
        (toJacOver 𝒥 ((baseChangeOver K L).map π ≫ 𝒥.abelJacobi L y)).left =
      (toJacOver 𝒥 ((baseChangeOver K L').map π ≫
        𝒥.abelJacobi L' (SmoothProjCurve.extendPoint i y))).left := by
  rw [toJacOver_left, toJacOver_left, Over.comp_left, Over.comp_left, Category.assoc,
    Category.assoc, SmoothProjCurve.baseChangeProj_naturality_assoc,
    𝒥.abelJacobi_baseChange L L' i y _ (SmoothProjCurve.extendPoint_left_baseChangeProj i y)]

/-- Moving the base point of `AJ ∘ π`, viewed in `J`, from `y₀` to `y₁` divides by a constant
(`abelJacobi_translate`). -/
theorem toJacOver_abelJacobi_translate {X Y : SmoothProjCurve K} (𝒥 : X.AbelJacobiSystem)
    (π : Y.toOver ⟶ X.toOver) (y₀ y₁ : X.Point L) :
    toJacOver 𝒥 ((baseChangeOver K L).map π ≫ 𝒥.abelJacobi L y₁) =
      toJacOver 𝒥 ((baseChangeOver K L).map π ≫ 𝒥.abelJacobi L y₀) /
        (toSpecOver (Y.baseChange L) ≫ specUnit ≫ toJacOver 𝒥 (y₁ ≫ 𝒥.abelJacobi L y₀)) := by
  rw [𝒥.abelJacobi_translate L y₀ y₁, GrpObj.comp_div, comp_toUnit_assoc, toJacOver_div,
    toJacOver_toUnit_comp]

end AbelJacobi

section Points

variable {K : Type} [Field K] {k : Type} [Field k] [Algebra K k] {Ω : Type} [Field Ω]
  [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] {X : SmoothProjCurve K}
  (𝒥 : X.AbelJacobiSystem)

local notation "sKΩ" => Spec.map (CommRingCat.ofHom (algebraMap K Ω))

/-- The point `t ∈ J(Ω)`, as a morphism `Spec Ω → J_k` over `k`, projects to `t` in `J`. -/
@[reassoc]
theorem pointMorph_left_fst (t : (ofTC 𝒥.J).Point Ω) :
    (pointMorph 𝒥 k t).left ≫ SmoothProjCurve.baseChangeFst 𝒥.J k =
      (Additive.toMul t : SAV.spec K Ω ⟶ 𝒥.J.toOver).left := by
  have h₁ := toJacOver_left 𝒥 (pointMorph 𝒥 k t)
  have h₂ : toJacOver 𝒥 (pointMorph 𝒥 k t) = specTower ≫ ptHom 𝒥 t :=
    (homEquivMul (SAV.spec k Ω) 𝒥.J.toOver).apply_symm_apply _
  rw [← h₁, h₂, Over.comp_left]
  exact Category.id_comp _

/-- The constant map at the image `t'` in `J_k(Ω)` of a point `s ∈ J(L)` along `e : L → Ω` has
`J`-coordinate the constant map at `s`, read along `e`. -/
theorem toJacOverTower_projSpecΩ_pointMorph (W : Over (Spec (.of k))) {L : Type} [Field L]
    [Algebra K L] (e : L →ₐ[K] Ω) (s : (ofTC 𝒥.J).Point L)
    (t' : (ofTC (𝒥.baseChange k).J).Point Ω)
    (ht : t' = AV.toBaseChange (k := k) (ofTC 𝒥.J) ((ofTC 𝒥.J).map e s)) :
    toJacOverTower 𝒥 (projSpecΩ Ω W ≫ pointMorph (𝒥.baseChange k) k t') =
      toSpecOver ((baseChangeOver k Ω).obj W) ≫ SAV.specMap e ≫
        (Additive.toMul s : SAV.spec K L ⟶ 𝒥.J.toOver) := by
  have h := AV.toBaseChange_fst (k := k) (ofTC 𝒥.J) ((ofTC 𝒥.J).map e s)
  rw [← ht] at h
  ext1
  rw [toJacOverTower_left, Over.comp_left, Category.assoc,
    pointMorph_left_fst_assoc (𝒥.baseChange k) t' (SmoothProjCurve.baseChangeFst 𝒥.J k)]
  exact congrArg (_ ≫ ·) h

/-- `AJ_z ∘ π` on `C_k`, read in `J` on `(C_k)_Ω`, is `AJ` at the image of `z` on `C_Ω`. -/
theorem toJacOverTower_abelJacobi_baseChange {Y : SmoothProjCurve K}
    (π : Y.toOver ⟶ X.toOver) (z : (X.baseChangeCurve k).Point k) :
    toJacOverTower 𝒥 (projΩ Ω (Y.baseChange k) ≫ (baseChangeOver K k).map π ≫
        (curveSelfIso (X := X.baseChangeCurve k)).inv ≫ (𝒥.baseChange k).abelJacobi k z) =
      (Over.map sKΩ).map (SmoothProjCurve.curveTowerIso k Ω Y).hom ≫
        toJacOver 𝒥 ((baseChangeOver K Ω).map π ≫ 𝒥.abelJacobi Ω
          (SmoothProjCurve.extendPoint (IsScalarTower.toAlgHom K k Ω)
            (z ≫ (SmoothProjCurve.curveTowerIso k k X).hom))) := by
  ext1
  rw [Over.comp_left, Over.map_map_left, ← baseChangeProj_toJacOver_abelJacobi,
    SmoothProjCurve.curveTowerIso, towerIso_hom_baseChangeProj_assoc, toJacOver_left,
    toJacOverTower_left, Over.comp_left, Over.comp_left, Over.comp_left, Over.comp_left,
    Category.assoc, Category.assoc, Category.assoc, Category.assoc,
    baseChange_abelJacobi_left_fst, curveSelfIso_inv_left_curveTowerIso_hom_left_assoc]
  rfl

end Points

section Deck

variable {K : Type} [Field K] {k : Type} [Field k] [Algebra K k] {Ω : Type} [Field Ω]
  [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω]
variable {F : Type} [Field F] [Algebra K F] {f : GK K F → Pi1 K F} {p : ℕ} [Fact p.Prime]
  (𝒞 : CoverTower f p)

local notation "K̄" => AlgebraicClosure K
local notation "sK̄" => Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))
local notation "sΩ" => Spec.map (CommRingCat.ofHom (algebraMap k Ω))
local notation "sKΩ" => Spec.map (CommRingCat.ofHom (algebraMap K Ω))

namespace CoverTower

/-- **`φ_n` under a lift of a deck transformation.** If an automorphism `σ'` of `(C_{n,k})_Ω`
lies over `τ_n(t)` along `e : K̄ → Ω`, then `φ_n ∘ σ' = φ_n + t` on `(C_{n,k})_Ω`, where `φ_n` is
read along `towerProj` (`CoverTower.τ_φ`). -/
theorem map_comp_towerProj_φ (e : K̄ →ₐ[K] Ω) (n : ℕ) (t : 𝒞.Deck n)
    (σ' : Aut (((𝒞.C n).baseChangeCurve k).baseChange Ω))
    (hσ : σ'.hom.left ≫ (SmoothProjCurve.curveTowerIso k Ω (𝒞.C n)).hom.left ≫
        SmoothProjCurve.baseChangeProj (𝒞.C n).toOver e =
      (SmoothProjCurve.curveTowerIso k Ω (𝒞.C n)).hom.left ≫
        SmoothProjCurve.baseChangeProj (𝒞.C n).toOver e ≫ (𝒞.τ n t).hom.left) :
    (Over.map sKΩ).map σ'.hom ≫ towerProj k (𝒞.C n) e ≫ 𝒞.φ n =
      (towerProj k (𝒞.C n) e ≫ 𝒞.φ n) * (toSpecOver _ ≫ SAV.specMap e ≫ 𝒞.deckPt t) := by
  rw [← Category.assoc, map_comp_towerProj (𝒞.C n) e hσ, Category.assoc, 𝒞.τ_φ]
  exact (MonObj.comp_mul _ _ _).trans (congrArg (_ * ·) (towerProj_toSpecOver_assoc _ _ _))

/-- **The `p^n`-th multiple of `φ_n` on `(C_{n,k})_Ω`** is `AJ_{x₀} ∘ π_n`, with `x₀` carried to
`X(Ω)` along `e : K̄ → Ω` (`CoverTower.φ_pow`, `abelJacobi_baseChange`). -/
theorem towerProj_φ_pow (e : K̄ →ₐ[K] Ω) (n : ℕ) :
    (towerProj k (𝒞.C n) e ≫ 𝒞.φ n) ^ p ^ n =
      (Over.map sKΩ).map (SmoothProjCurve.curveTowerIso k Ω (𝒞.C n)).hom ≫
        toJacOver 𝒞.𝒥X ((baseChangeOver K Ω).map (𝒞.π n) ≫
          𝒞.𝒥X.abelJacobi Ω (SmoothProjCurve.extendPoint e 𝒞.x₀)) := by
  rw [← MonObj.comp_pow, 𝒞.φ_pow, ← toJacOver_eq]
  ext1
  rw [Over.comp_left, Over.comp_left, towerProj_left, Category.assoc,
    baseChangeProj_toJacOver_abelJacobi, Over.map_map_left]

/-- **A lift of a deck transformation lies over `X_k`.** If an automorphism `σ'` of
`(C_{n,k})_Ω` lies over `τ_n(t)` along `e : K̄ → Ω`, then `π_n ∘ σ' = π_n` on `(C_{n,k})_Ω`
(`CoverTower.τ_π`). -/
@[reassoc]
theorem map_comp_projΩ_π (e : K̄ →ₐ[K] Ω) (n : ℕ) (t : 𝒞.Deck n)
    (σ' : Aut (((𝒞.C n).baseChangeCurve k).baseChange Ω))
    (hσ : σ'.hom.left ≫ (SmoothProjCurve.curveTowerIso k Ω (𝒞.C n)).hom.left ≫
        SmoothProjCurve.baseChangeProj (𝒞.C n).toOver e =
      (SmoothProjCurve.curveTowerIso k Ω (𝒞.C n)).hom.left ≫
        SmoothProjCurve.baseChangeProj (𝒞.C n).toOver e ≫ (𝒞.τ n t).hom.left) :
    (Over.map sΩ).map σ'.hom ≫ projΩ Ω ((𝒞.C n).baseChange k) ≫
        (baseChangeOver K k).map (𝒞.π n) =
      projΩ Ω ((𝒞.C n).baseChange k) ≫ (baseChangeOver K k).map (𝒞.π n) := by
  have h : (Over.map sKΩ).map σ'.hom ≫ towerProj k (𝒞.C n) e ≫
      (Over.map sK̄).map ((baseChangeOver K K̄).map (𝒞.π n)) =
      towerProj k (𝒞.C n) e ≫ (Over.map sK̄).map ((baseChangeOver K K̄).map (𝒞.π n)) := by
    rw [← Category.assoc, map_comp_towerProj (𝒞.C n) e hσ, Category.assoc, ← Functor.map_comp,
      𝒞.τ_π]
  have hl := congrArg (fun g ↦ g.left ≫ bcFst K̄ 𝒞.X.toOver) h
  simp only [Over.comp_left, Over.map_map_left, Category.assoc, bcFst_map,
    towerProj_left_bcFst_assoc] at hl
  ext1
  apply bc_ext (L := k)
  · simp only [Over.comp_left, Over.map_map_left, Category.assoc, bcFst_map]
    exact hl
  · exact (Over.w _).trans (Over.w _).symm

/-- **The `J`-coordinate under a lift of a deck transformation.** Let `u : (C_{n,k})_Ω → J_k`
satisfy `p^n u = AJ_z ∘ π_n`, and let `σ'` lie over `τ_n(t)` along `e : K̄ → Ω`. Then
`u ∘ σ' = u + t'`, where `t'` is the image of `t` in `J_k(Ω)`.

Proof. In `J`, `p^n u` and the `p^n`-th multiple `AJ_{x₀} ∘ π_n` of `φ_n` differ by a constant
(`abelJacobi_translate`), so `u - φ_n` is invariant under `σ'`
(`map_comp_eq_of_pow_eq_toSpecOver_comp`), and `φ_n ∘ σ' = φ_n + t` (`CoverTower.τ_φ`). -/
theorem map_comp_eq_mul_pointMorph [CharZero k] [IsAlgClosed Ω] (e : K̄ →ₐ[K] Ω) (n : ℕ)
    {z : (𝒞.X.baseChangeCurve k).Point k}
    (u : (Over.map sΩ).obj (((𝒞.C n).baseChangeCurve k).baseChange Ω) ⟶
      (jac (𝒞.𝒥X.baseChange k) k).toOver)
    (hu : u ^ p ^ n = projΩ Ω ((𝒞.C n).baseChange k) ≫ (baseChangeOver K k).map (𝒞.π n) ≫
      (curveSelfIso (X := 𝒞.X.baseChangeCurve k)).inv ≫ (𝒞.𝒥X.baseChange k).abelJacobi k z)
    (t : 𝒞.Deck n) (t' : (ofTC (𝒞.𝒥X.baseChange k).J).Point Ω)
    (ht : t' = AV.toBaseChange (k := k) (ofTC 𝒞.𝒥X.J) ((ofTC 𝒞.𝒥X.J).map e
      ((Multiplicative.toAdd t : TateModuleLevel p ((ofTC 𝒞.𝒥X.J).Point K̄) n) :
        (ofTC 𝒞.𝒥X.J).Point K̄)))
    (σ' : Aut (((𝒞.C n).baseChangeCurve k).baseChange Ω))
    (hσ : σ'.hom.left ≫ (SmoothProjCurve.curveTowerIso k Ω (𝒞.C n)).hom.left ≫
        SmoothProjCurve.baseChangeProj (𝒞.C n).toOver e =
      (SmoothProjCurve.curveTowerIso k Ω (𝒞.C n)).hom.left ≫
        SmoothProjCurve.baseChangeProj (𝒞.C n).toOver e ≫ (𝒞.τ n t).hom.left) :
    (Over.map sΩ).map σ'.hom ≫ u =
      u * (projSpecΩ Ω ((𝒞.C n).baseChange k) ≫ pointMorph (𝒞.𝒥X.baseChange k) k t') := by
  have : CharZero K := RingHom.charZero (algebraMap K k)
  have : IsIntegral (((𝒞.C n).baseChangeCurve k).baseChange Ω).left :=
    SmoothProjCurve.isIntegral_baseChange _ _
  have hN : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
  apply toJacOverTower_injective 𝒞.𝒥X
  rw [toJacOverTower_comp, toJacOverTower_mul,
    toJacOverTower_projSpecΩ_pointMorph 𝒞.𝒥X _ e _ t' ht]
  obtain ⟨c, hc⟩ : ∃ c : SAV.spec K Ω ⟶ 𝒞.𝒥X.J.toOver, toJacOverTower 𝒞.𝒥X u ^ p ^ n =
      (towerProj k (𝒞.C n) e ≫ 𝒞.φ n) ^ p ^ n /
        (toSpecOver (((𝒞.C n).baseChangeCurve k).baseChange Ω) ≫ c) :=
    ⟨_, by
      rw [← toJacOverTower_pow, hu, toJacOverTower_abelJacobi_baseChange,
        toJacOver_abelJacobi_translate 𝒞.𝒥X (𝒞.π n) (SmoothProjCurve.extendPoint e 𝒞.x₀),
        GrpObj.comp_div, map_toSpecOver_assoc, ← 𝒞.towerProj_φ_pow e n]⟩
  have hrig := map_comp_eq_of_pow_eq_toSpecOver_comp 𝒞.𝒥X.J hN
    (toJacOverTower 𝒞.𝒥X u / (towerProj k (𝒞.C n) e ≫ 𝒞.φ n)) c⁻¹
    (by rw [div_pow, hc, div_div_cancel_left, GrpObj.comp_inv]) σ'.hom
  calc (Over.map sKΩ).map σ'.hom ≫ toJacOverTower 𝒞.𝒥X u =
        (Over.map sKΩ).map σ'.hom ≫
          (toJacOverTower 𝒞.𝒥X u / (towerProj k (𝒞.C n) e ≫ 𝒞.φ n) *
            (towerProj k (𝒞.C n) e ≫ 𝒞.φ n)) := by
        rw [div_mul_cancel]
    _ = toJacOverTower 𝒞.𝒥X u / (towerProj k (𝒞.C n) e ≫ 𝒞.φ n) *
          ((towerProj k (𝒞.C n) e ≫ 𝒞.φ n) *
            (toSpecOver _ ≫ SAV.specMap e ≫ 𝒞.deckPt t)) := by
        rw [MonObj.comp_mul, hrig, 𝒞.map_comp_towerProj_φ e n t σ' hσ]
    _ = toJacOverTower 𝒞.𝒥X u * (toSpecOver _ ≫ SAV.specMap e ≫ 𝒞.deckPt t) := by
        rw [← mul_assoc, div_mul_cancel]

end CoverTower

end Deck

end SectionConjecture
