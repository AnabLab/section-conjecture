import SectionConjecture.PartI.MetroTower
import SectionConjecture.PartI.LocalCovers
import SectionConjecture.PartI.LocalCoverCurve
import SectionConjecture.Standard.GaloisDescentInfinite

/-!
# The tower over a completion is the tower of local covers (#557, step L0)

Draft §5, `splitglobal.tex` l.15–20: "Assume at finite places outside a fixed finite set of
residue characteristics `S₀` that `s_p` is the pro-`p` abelian section of a local point. At each
such place `C_n` identifies with the pullback of `[p^n]` by the Abel map based at that point.
Indeed the splitting gives a rational lift above it. The unique pointed geometric isomorphism of
the covers thus descends. These descriptions are compatible over all levels."

For a field `k` over `K` (in the draft a completion `K_w`), a point `z : Spec k → X` and a lift
`z' : Spec k → C_n` of it, as the hypothesis `hloc` of `metrotower` provides, there is exactly one
isomorphism `C_{n,k} ≅ X_k ×_{J,[p^n]} J` over `X_k` that sends `z'` to `o_n = (z, 0)`
(`CoverTower.existsUnique_localCoverIso`). Here the right side is `LocalCover.level 𝒞.𝒥X z 1 p n`,
the local cover of §2 with `M = 1`. These isomorphisms are compatible with every map
`C_n → C_b` over `X` that matches the lifts (`CoverTower.localCoverIso_comp`). `CoverTower`
has no maps `C_n → C_b`, so the compatibility is stated for any such map.
-/

noncomputable section

namespace SectionConjecture

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory TauCeti.AlgebraicGeometry
open scoped CategoryTheory.MonObj

variable {K : Type} [Field K]

/-- A point `Spec k → Y` over `K`, as a `k`-point of the base change `Y_k`. -/
def specPoint {k : Type} [Field k] [Algebra K k] {Y : Over (Spec (.of K))}
    (z : SAV.spec K k ⟶ Y) : 𝟙_ (Over (Spec (.of k))) ⟶ (baseChangeOver K k).obj Y :=
  Over.homMk (pullback.lift z.left (𝟙 _) (by simp)) (pullback.lift_snd _ _ _)

/-! ### Helpers for the local cover isomorphism -/

namespace MetroLocal

/-! ### Rigidity of maps into an étale separated scheme -/

/-- **Rigidity**: two morphisms from a connected scheme `Y` to a scheme `Z` étale and separated
over `S`, that agree over `S` and at one point, are equal. The equalizer is the pullback of the
diagonal of `Z/S`, which is an open and closed immersion. -/
theorem eq_of_etale_of_connected {Y Z S T : Scheme} (q : Z ⟶ S) [Etale q]
    [IsSeparated q] (f g : Y ⟶ Z) (hfg : f ≫ q = g ≫ q) [ConnectedSpace Y] (y : T ⟶ Y)
    [Nonempty T] (hy : y ≫ f = y ≫ g) : f = g := by
  let h : Y ⟶ pullback q q := pullback.lift f g hfg
  have h1 : IsOpenImmersion (pullback.snd (pullback.diagonal q) h) := inferInstance
  have h2 : IsClosedImmersion (pullback.snd (pullback.diagonal q) h) := inferInstance
  have hclopen : IsClopen (Set.range (pullback.snd (pullback.diagonal q) h)) :=
    ⟨(pullback.snd (pullback.diagonal q) h).isClosedEmbedding.isClosed_range,
      (pullback.snd (pullback.diagonal q) h).isOpenEmbedding.isOpen_range⟩
  have hne : (Set.range (pullback.snd (pullback.diagonal q) h)).Nonempty := by
    obtain ⟨t⟩ := ‹Nonempty T›
    let u : T ⟶ pullback (pullback.diagonal q) h :=
      pullback.lift (y ≫ f) y (by
        apply pullback.hom_ext <;>
          simp only [Category.assoc, pullback.diagonal_fst, pullback.diagonal_snd,
            Category.comp_id, h, pullback.lift_fst, pullback.lift_snd, hy])
    exact ⟨_, u t, by rw [← Scheme.Hom.comp_apply, pullback.lift_snd]⟩
  have hsurj : Function.Surjective (pullback.snd (pullback.diagonal q) h) := by
    rw [← Set.range_eq_univ]
    exact (isClopen_iff.mp hclopen).resolve_left hne.ne_empty
  have : Surjective (pullback.snd (pullback.diagonal q) h) := ⟨hsurj⟩
  have : IsIso (pullback.snd (pullback.diagonal q) h) :=
    (isIso_iff_isOpenImmersion_and_surjective _).mpr ⟨inferInstance, inferInstance⟩
  have hf : f = inv (pullback.snd (pullback.diagonal q) h) ≫ pullback.fst _ _ := by
    rw [IsIso.eq_inv_comp, ← pullback.lift_fst f g hfg, ← Category.assoc, ← pullback.condition]
    simp
  have hg : g = inv (pullback.snd (pullback.diagonal q) h) ≫ pullback.fst _ _ := by
    rw [IsIso.eq_inv_comp, ← pullback.lift_snd f g hfg, ← Category.assoc, ← pullback.condition]
    simp
  rw [hf, hg]

section FieldChange

variable {L L' : Type} [Field L] [Algebra K L] [Field L'] [Algebra K L'] (i : L →ₐ[K] L')

/-- `Spec L' → Spec L` for a `K`-algebra map `i : L → L'`. -/
abbrev specOf : Spec (.of L') ⟶ Spec (.of L) := Spec.map (CommRingCat.ofHom i.toRingHom)

/-- `specOf` is compatible with composition. -/
theorem specOf_comp :
    specOf i ≫ Spec.map (CommRingCat.ofHom (algebraMap K L)) =
      Spec.map (CommRingCat.ofHom (algebraMap K L')) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  exact i.comp_algebraMap

/-- Morphisms into a base change `Y_L` are equal if their projections to `Y` are. -/
theorem baseChange_hom_ext {Y : Over (Spec (.of K))} {W : Over (Spec (.of L))}
    {f g : W ⟶ (baseChangeOver K L).obj Y}
    (h : f.left ≫ pullback.fst _ _ = g.left ≫ pullback.fst _ _) : f = g := by
  ext1
  apply pullback.hom_ext h
  exact (Over.w f).trans (Over.w g).symm

@[reassoc]
theorem baseChange_condition (Y : Over (Spec (.of K))) :
    pullback.fst ((baseChangeOver K L).obj Y).hom (specOf i) ≫
      pullback.snd Y.hom (Spec.map (CommRingCat.ofHom (algebraMap K L))) =
        pullback.snd _ _ ≫ specOf i :=
  pullback.condition

/-- **Iterated base change** `(Y_L)_{L'} ≅ Y_{L'}` along a `K`-algebra map `i : L → L'`. -/
def bcComp (Y : Over (Spec (.of K))) :
    (Over.pullback (specOf i)).obj ((baseChangeOver K L).obj Y) ≅ (baseChangeOver K L').obj Y where
  hom := Over.homMk (pullback.lift (pullback.fst _ _ ≫ pullback.fst _ _) (pullback.snd _ _) (by
    rw [Category.assoc, pullback.condition, baseChange_condition_assoc, specOf_comp]))
    (pullback.lift_snd _ _ _)
  inv := Over.homMk (pullback.lift (pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ specOf i)
    (by rw [pullback.condition, Category.assoc, specOf_comp]))
    (pullback.snd _ _) (pullback.lift_snd _ _ _)) (pullback.lift_snd _ _ _)
  hom_inv_id := by
    ext1
    apply pullback.hom_ext
    · apply pullback.hom_ext
      · simp only [Over.comp_left, Over.homMk_left, Over.id_left, Category.assoc,
          Category.id_comp, pullback.lift_fst]
      · simp only [Over.comp_left, Over.homMk_left, Over.id_left, Category.assoc,
          Category.id_comp, pullback.lift_fst, pullback.lift_snd, pullback.lift_snd_assoc,
          baseChange_condition]
    · simp only [Over.comp_left, Over.homMk_left, Over.id_left, Category.assoc,
        Category.id_comp, pullback.lift_snd]
  inv_hom_id := by
    ext1
    apply pullback.hom_ext
    · simp only [Over.comp_left, Over.homMk_left, Over.id_left, Category.assoc,
        Category.id_comp, pullback.lift_fst, pullback.lift_fst_assoc]
    · simp only [Over.comp_left, Over.homMk_left, Over.id_left, Category.assoc,
        Category.id_comp, pullback.lift_snd]

@[reassoc (attr := simp)]
theorem bcComp_hom_fst (Y : Over (Spec (.of K))) :
    (bcComp i Y).hom.left ≫ pullback.fst _ _ = pullback.fst _ _ ≫ pullback.fst _ _ :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem bcComp_inv_fst_fst (Y : Over (Spec (.of K))) :
    (bcComp i Y).inv.left ≫ pullback.fst _ _ ≫ pullback.fst _ _ = pullback.fst _ _ := by
  simp only [bcComp, Over.homMk_left, pullback.lift_fst, pullback.lift_fst_assoc]

/-- `bcComp` is natural in `Y`. -/
theorem bcComp_naturality {Y Y' : Over (Spec (.of K))} (f : Y ⟶ Y') :
    (Over.pullback (specOf i)).map ((baseChangeOver K L).map f) ≫ (bcComp i Y').hom =
      (bcComp i Y).hom ≫ (baseChangeOver K L').map f := by
  apply baseChange_hom_ext
  simp only [Over.comp_left, Over.pullback_map_left, Category.assoc, bcComp_hom_fst,
    bcComp_hom_fst_assoc, pullback.lift_fst, pullback.lift_fst_assoc]

/-- The point `Spec L' → (Spec L)_{L'}`, the unit over `L'` mapping to the base change of the
unit over `L`. -/
def unitChange : 𝟙_ (Over (Spec (.of L'))) ⟶ (Over.pullback (specOf i)).obj (𝟙_ _) :=
  Over.homMk (pullback.lift (specOf i) (𝟙 _) (by simp)) (pullback.lift_snd _ _ _)

variable {X : SmoothProjCurve K} (𝒥 : X.AbelJacobiSystem)

/-- The `L'`-point of `X` over an `L`-point `y`. -/
def pointChange (y : X.Point L) : X.Point L' :=
  unitChange i ≫ (Over.pullback (specOf i)).map y ≫ (bcComp i X.toOver).hom

/-- The first component of `pointChange`. -/
theorem pointChange_fst (y : X.Point L) :
    (pointChange i y).left ≫ pullback.fst _ _ = specOf i ≫ y.left ≫ pullback.fst _ _ := by
  simp only [pointChange, unitChange, Over.comp_left, Over.homMk_left, Over.pullback_map_left,
    Category.assoc, bcComp_hom_fst, pullback.lift_fst_assoc]

/-- `pointChange` composed with the projection to `X`. -/
theorem pointChange_baseChangeProj (y : X.Point L) :
    (pointChange i y).left ≫ SmoothProjCurve.baseChangeProj X.toOver i = specOf i ≫ y.left := by
  apply pullback.hom_ext
  · rw [Category.assoc, SmoothProjCurve.baseChangeProj, pullback.lift_fst, Category.comp_id,
      pointChange_fst, Category.assoc]
  · have h₁ : (pointChange i y).left ≫ pullback.snd _ _ = 𝟙 _ := Over.w (pointChange i y)
    have h₂ : y.left ≫ pullback.snd _ _ = 𝟙 _ := Over.w y
    rw [Category.assoc, SmoothProjCurve.baseChangeProj, pullback.lift_snd, ← Category.assoc, h₁,
      Category.assoc, h₂, Category.id_comp]
    exact (Category.comp_id _).symm

omit [Algebra K L'] in
/-- A morphism into `J_L`, viewed over `K`, is its projection to `J`. -/
theorem toJacOver_left {W : Over (Spec (.of L))} (a : W ⟶ (LocalCover.jac 𝒥 L).toOver) :
    (LocalCover.toJacOver 𝒥 a).left = a.left ≫ SmoothProjCurve.baseChangeFst 𝒥.J L := by
  rw [LocalCover.toJacOver_eq]
  rfl

omit [Algebra K L'] in
/-- `[N]` on `J_L` is the base change of `[N]` on `J`. -/
theorem mulMap_left_fst (N : ℕ) :
    (LocalCover.mulMap 𝒥 L N).left ≫ SmoothProjCurve.baseChangeFst 𝒥.J L =
      SmoothProjCurve.baseChangeFst 𝒥.J L ≫ ((𝟙 𝒥.J.toOver) ^ N).left := by
  have h := LocalCover.toJacOver_pow 𝒥 (𝟙 (LocalCover.jac 𝒥 L).toOver) N
  rw [← LocalCover.comp_mulMap, Category.id_comp] at h
  rw [← toJacOver_left, h, ← Category.comp_id (LocalCover.toJacOver 𝒥 (𝟙 _)),
    ← MonObj.comp_pow, Over.comp_left, toJacOver_left, Over.id_left]
  exact congrArg (· ≫ _) (Category.id_comp _)

@[reassoc]
theorem bcComp_hom_baseChangeProj :
    (bcComp i X.toOver).hom.left ≫ SmoothProjCurve.baseChangeProj X.toOver i =
      pullback.fst _ _ := by
  apply pullback.hom_ext
  · rw [Category.assoc, SmoothProjCurve.baseChangeProj, pullback.lift_fst, Category.comp_id,
      bcComp_hom_fst]
  · rw [Category.assoc, SmoothProjCurve.baseChangeProj, pullback.lift_snd, ← Category.assoc]
    simp only [bcComp, Over.homMk_left, pullback.lift_snd]
    exact (baseChange_condition i X.toOver).symm

/-- The iterated base change `(J_L)_{L'} ≅ J_{L'}` of the Jacobian. -/
def jacComp :
    (Over.pullback (specOf i)).obj (LocalCover.jac 𝒥 L).toOver ≅ (LocalCover.jac 𝒥 L').toOver :=
  bcComp i 𝒥.J.toOver

@[reassoc (attr := simp)]
theorem jacComp_hom_fst :
    (jacComp i 𝒥).hom.left ≫ SmoothProjCurve.baseChangeFst 𝒥.J L' =
      pullback.fst _ _ ≫ SmoothProjCurve.baseChangeFst 𝒥.J L :=
  bcComp_hom_fst i 𝒥.J.toOver

omit [Algebra K L'] in
theorem jac_hom_ext {W : Over (Spec (.of L))} {f g : W ⟶ (LocalCover.jac 𝒥 L).toOver}
    (h : f.left ≫ SmoothProjCurve.baseChangeFst 𝒥.J L =
      g.left ≫ SmoothProjCurve.baseChangeFst 𝒥.J L) : f = g :=
  baseChange_hom_ext h

/-- The Abel maps over `L` and `L'` match under the iterated base change. -/
theorem abelEmbedding_change (y : X.Point L) :
    (Over.pullback (specOf i)).map (LocalCover.abelEmbedding 𝒥 y) ≫ (jacComp i 𝒥).hom =
      (bcComp i X.toOver).hom ≫ LocalCover.abelEmbedding 𝒥 (pointChange i y) := by
  apply jac_hom_ext
  rw [Over.comp_left, Over.comp_left, Category.assoc, Category.assoc, jacComp_hom_fst,
    ← 𝒥.abelJacobi_baseChange L L' i y (pointChange i y) (pointChange_baseChangeProj i y),
    bcComp_hom_baseChangeProj_assoc]
  simp only [Over.pullback_map_left, pullback.lift_fst_assoc]
  exact Category.assoc _ _ _

/-- Multiplication by `N` over `L` and `L'` match under the iterated base change. -/
theorem mulMap_change (N : ℕ) :
    (Over.pullback (specOf i)).map (LocalCover.mulMap 𝒥 L N) ≫ (jacComp i 𝒥).hom =
      (jacComp i 𝒥).hom ≫ LocalCover.mulMap 𝒥 L' N := by
  apply jac_hom_ext
  rw [Over.comp_left, Over.comp_left, Category.assoc, Category.assoc, mulMap_left_fst,
    jacComp_hom_fst_assoc, jacComp_hom_fst]
  simp only [Over.pullback_map_left, pullback.lift_fst_assoc]
  rw [Category.assoc, mulMap_left_fst]

/-- **The local cover under a change of field**: `(C_N)_{L'}` is the local cover of `X_{L'}` at
the image of the point. -/
def coverChange (y : X.Point L) (N : ℕ) :
    (Over.pullback (specOf i)).obj (LocalCover.cover 𝒥 y N) ≅
      LocalCover.cover 𝒥 (pointChange i y) N :=
  PreservesPullback.iso (Over.pullback (specOf i)) _ _ ≪≫
    @asIso _ _ _ _ _ (pullback.map_isIso _ _ _ _ (bcComp i X.toOver).hom (jacComp i 𝒥).hom
      (jacComp i 𝒥).hom (abelEmbedding_change i 𝒥 y) (mulMap_change i 𝒥 N))

@[reassoc (attr := simp)]
theorem coverChange_hom_toCurve (y : X.Point L) (N : ℕ) :
    (coverChange i 𝒥 y N).hom ≫ LocalCover.toCurve 𝒥 (pointChange i y) N =
      (Over.pullback (specOf i)).map (LocalCover.toCurve 𝒥 y N) ≫ (bcComp i X.toOver).hom := by
  dsimp only [coverChange, LocalCover.cover, LocalCover.toCurve]
  rw [Iso.trans_hom, asIso_hom, Category.assoc, pullback.map, pullback.lift_fst,
    PreservesPullback.iso_hom_fst_assoc]

@[reassoc (attr := simp)]
theorem coverChange_hom_toJac (y : X.Point L) (N : ℕ) :
    (coverChange i 𝒥 y N).hom ≫ LocalCover.toJac 𝒥 (pointChange i y) N =
      (Over.pullback (specOf i)).map (LocalCover.toJac 𝒥 y N) ≫ (jacComp i 𝒥).hom := by
  dsimp only [coverChange, LocalCover.cover, LocalCover.toJac]
  rw [Iso.trans_hom, asIso_hom, Category.assoc, pullback.map, pullback.lift_snd,
    PreservesPullback.iso_hom_snd_assoc]

end FieldChange

section Shift

open CartesianMonoidalCategory

variable {L : Type} [Field L] [Algebra K L] {X : SmoothProjCurve K} (𝒥 : X.AbelJacobiSystem)
  {N : ℕ}

variable (y₀ y₁ : X.Point L) (c : 𝟙_ _ ⟶ (LocalCover.jac 𝒥 L).toOver)
  (hc : c ^ N = y₁ ≫ LocalCover.abelEmbedding 𝒥 y₀)

include hc in
theorem shift_condition :
    LocalCover.toCurve 𝒥 y₀ N ≫ LocalCover.abelEmbedding 𝒥 y₁ =
      (LocalCover.toJac 𝒥 y₀ N * (toUnit _ ≫ c)⁻¹) ≫ LocalCover.mulMap 𝒥 L N := by
  rw [LocalCover.comp_mulMap, mul_pow, inv_pow, ← MonObj.comp_pow, hc,
    ← LocalCover.comp_mulMap L 𝒥 (LocalCover.toJac 𝒥 y₀ N) N,
    ← LocalCover.toCurve_abelEmbedding,
    show LocalCover.abelEmbedding 𝒥 y₁ = _ from 𝒥.abelJacobi_translate L y₀ y₁,
    GrpObj.comp_div, ← Category.assoc (LocalCover.toCurve 𝒥 y₀ N) (toUnit _), comp_toUnit,
    div_eq_mul_inv]

include hc in
theorem shift_condition' :
    LocalCover.toCurve 𝒥 y₁ N ≫ LocalCover.abelEmbedding 𝒥 y₀ =
      (LocalCover.toJac 𝒥 y₁ N * (toUnit _ ≫ c)) ≫ LocalCover.mulMap 𝒥 L N := by
  rw [LocalCover.comp_mulMap, mul_pow, ← MonObj.comp_pow, hc,
    ← LocalCover.comp_mulMap L 𝒥 (LocalCover.toJac 𝒥 y₁ N) N,
    ← LocalCover.toCurve_abelEmbedding,
    show LocalCover.abelEmbedding 𝒥 y₁ = _ from 𝒥.abelJacobi_translate L y₀ y₁,
    GrpObj.comp_div, ← Category.assoc (LocalCover.toCurve 𝒥 y₁ N) (toUnit _), comp_toUnit,
    div_mul_cancel]

/-- The map `(x, u) ↦ (x, u · c⁻¹)` from the local cover at `y₀` to the one at `y₁`. -/
def shiftHom : LocalCover.cover 𝒥 y₀ N ⟶ LocalCover.cover 𝒥 y₁ N :=
  pullback.lift _ _ (shift_condition 𝒥 y₀ y₁ c hc)

/-- The map `(x, u) ↦ (x, u · c)` from the local cover at `y₁` to the one at `y₀`. -/
def shiftInv : LocalCover.cover 𝒥 y₁ N ⟶ LocalCover.cover 𝒥 y₀ N :=
  pullback.lift _ _ (shift_condition' 𝒥 y₀ y₁ c hc)

@[reassoc (attr := simp)]
theorem shiftHom_toCurve :
    shiftHom 𝒥 y₀ y₁ c hc ≫ LocalCover.toCurve 𝒥 y₁ N = LocalCover.toCurve 𝒥 y₀ N :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem shiftHom_toJac :
    shiftHom 𝒥 y₀ y₁ c hc ≫ LocalCover.toJac 𝒥 y₁ N =
      LocalCover.toJac 𝒥 y₀ N * (toUnit _ ≫ c)⁻¹ :=
  pullback.lift_snd _ _ _

@[reassoc (attr := simp)]
theorem shiftInv_toCurve :
    shiftInv 𝒥 y₀ y₁ c hc ≫ LocalCover.toCurve 𝒥 y₀ N = LocalCover.toCurve 𝒥 y₁ N :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem shiftInv_toJac :
    shiftInv 𝒥 y₀ y₁ c hc ≫ LocalCover.toJac 𝒥 y₀ N =
      LocalCover.toJac 𝒥 y₁ N * (toUnit _ ≫ c) :=
  pullback.lift_snd _ _ _

/-- **Moving the base point of a local cover**: if `c ^ N = AJ_{y₀}(y₁)`, then
`(x, u) ↦ (x, u · c⁻¹)` is an isomorphism from the local cover at `y₀` to the one at `y₁`. -/
def shift : LocalCover.cover 𝒥 y₀ N ≅ LocalCover.cover 𝒥 y₁ N where
  hom := shiftHom 𝒥 y₀ y₁ c hc
  inv := shiftInv 𝒥 y₀ y₁ c hc
  hom_inv_id := by
    refine LocalCover.hom_ext 𝒥 y₀ ?_ ?_
    · rw [Category.assoc, shiftInv_toCurve, shiftHom_toCurve, Category.id_comp]
    · rw [Category.assoc, shiftInv_toJac, MonObj.comp_mul, shiftHom_toJac,
        ← Category.assoc _ (toUnit _), comp_toUnit, inv_mul_cancel_right, Category.id_comp]
  inv_hom_id := by
    refine LocalCover.hom_ext 𝒥 y₁ ?_ ?_
    · rw [Category.assoc, shiftHom_toCurve, shiftInv_toCurve, Category.id_comp]
    · rw [Category.assoc, shiftHom_toJac, MonObj.comp_mul, shiftInv_toJac, GrpObj.comp_inv,
        ← Category.assoc _ (toUnit _), comp_toUnit, mul_inv_cancel_right, Category.id_comp]

end Shift

section PointedChange

open CartesianMonoidalCategory

variable {L L' : Type} [Field L] [Algebra K L] [Field L'] [Algebra K L'] (i : L →ₐ[K] L')

/-- `unitChange` is a section of the map to the terminal object. -/
@[reassoc (attr := simp)]
theorem toUnit_unitChange :
    toUnit ((Over.pullback (specOf i)).obj (𝟙_ _)) ≫ unitChange i = 𝟙 _ := by
  ext1
  apply pullback.hom_ext
  · simp only [unitChange, Over.comp_left, Over.homMk_left, Category.assoc, pullback.lift_fst,
      Over.id_left, Category.id_comp]
    have h₁ : (toUnit ((Over.pullback (specOf i)).obj (𝟙_ (Over (Spec (.of L)))))).left =
        pullback.snd _ _ := by
      simp
    rw [h₁]
    exact (pullback.condition (f := (𝟙_ (Over (Spec (.of L)))).hom) (g := specOf i)).symm.trans
      (Category.comp_id _)
  · simp only [unitChange, Over.comp_left, Over.homMk_left, Category.assoc, pullback.lift_snd,
      Over.id_left, Category.id_comp, Category.comp_id]
    simp

/-- A point of `(Y_L)_{L'}` factors through the unit. -/
theorem map_bcComp_eq_toUnit {Y : Over (Spec (.of K))}
    (y : 𝟙_ _ ⟶ (baseChangeOver K L).obj Y) :
    (Over.pullback (specOf i)).map y ≫ (bcComp i Y).hom =
      toUnit _ ≫ unitChange i ≫ (Over.pullback (specOf i)).map y ≫ (bcComp i Y).hom := by
  rw [toUnit_unitChange_assoc]

/-- `pointChange` commutes with base change of morphisms. -/
theorem pointChange_comp {X Y : SmoothProjCurve K} (y : X.Point L) (g : X.toOver ⟶ Y.toOver) :
    pointChange i y ≫ (baseChangeOver K L').map g =
      pointChange i (y ≫ (baseChangeOver K L).map g) := by
  rw [pointChange, pointChange, Category.assoc, Category.assoc, ← bcComp_naturality,
    Functor.map_comp, Category.assoc]

omit [Algebra K L'] in
/-- The unit of `J_L` lies over the unit of `J`. -/
theorem eta_left_fst {X : SmoothProjCurve K} (𝒥 : X.AbelJacobiSystem) :
    η[(LocalCover.jac 𝒥 L).toOver].left ≫ SmoothProjCurve.baseChangeFst 𝒥.J L =
      Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ η[𝒥.J.toOver].left := by
  have h1 : (1 : 𝟙_ (Over (Spec (.of L))) ⟶ (LocalCover.jac 𝒥 L).toOver) =
      η[(LocalCover.jac 𝒥 L).toOver] := by
    rw [Hom.one_def, toUnit_unit, Category.id_comp]
  rw [← h1, ← LocalCover.jacPoint_zero 𝒥, ← toJacOver_left 𝒥]
  change (((Over.mapPullbackAdj _).homEquiv _ _).symm (LocalCover.jacPoint 𝒥 0)).left = _
  rw [LocalCover.homEquiv_symm_jacPoint]
  change (LocalCover.unitSpec ≫ (1 : SAV.spec K L ⟶ 𝒥.J.toOver)).left = _
  rw [Over.comp_left, Hom.one_def, Over.comp_left]
  have h3 : (toUnit (SAV.spec K L)).left = Spec.map (CommRingCat.ofHom (algebraMap K L)) :=
    (Category.comp_id _).symm.trans (Over.w (toUnit _))
  rw [h3]
  exact Category.id_comp _


/-- `specPoint` commutes with composition. -/
theorem specPoint_comp {k : Type} [Field k] [Algebra K k] {Y Y' : Over (Spec (.of K))}
    (s : SAV.spec K k ⟶ Y) (g : Y ⟶ Y') :
    specPoint s ≫ (baseChangeOver K k).map g = specPoint (s ≫ g) := by
  apply baseChange_hom_ext
  simp only [specPoint, Over.comp_left, Over.homMk_left, Over.pullback_map_left, Category.assoc,
    pullback.lift_fst, pullback.lift_fst_assoc]

/-- The forward map of `shift`. -/
theorem shift_hom {L : Type} [Field L] [Algebra K L] {X : SmoothProjCurve K}
    (𝒥 : X.AbelJacobiSystem) {N : ℕ} (y₀ y₁ : X.Point L)
    (c : 𝟙_ _ ⟶ (LocalCover.jac 𝒥 L).toOver) (hc : c ^ N = y₁ ≫ LocalCover.abelEmbedding 𝒥 y₀) :
    (shift 𝒥 y₀ y₁ c hc).hom = shiftHom 𝒥 y₀ y₁ c hc :=
  rfl

/-- The base change of `o_N` is `o_N` of the base change. -/
theorem map_basePoint_coverChange {L L' : Type} [Field L] [Algebra K L] [Field L'] [Algebra K L']
    (i : L →ₐ[K] L') {X : SmoothProjCurve K} (𝒥 : X.AbelJacobiSystem) (y : X.Point L) (N : ℕ) :
    (Over.pullback (specOf i)).map (LocalCover.basePoint 𝒥 y N) ≫ (coverChange i 𝒥 y N).hom =
      toUnit _ ≫ LocalCover.basePoint 𝒥 (pointChange i y) N := by
  refine LocalCover.hom_ext 𝒥 _ ?_ ?_
  · rw [Category.assoc, coverChange_hom_toCurve, ← Functor.map_comp_assoc,
      LocalCover.basePoint_toCurve, Category.assoc, LocalCover.basePoint_toCurve,
      map_bcComp_eq_toUnit, pointChange]
  · rw [Category.assoc, coverChange_hom_toJac, ← Functor.map_comp_assoc,
      LocalCover.basePoint_toJac, Category.assoc, LocalCover.basePoint_toJac]
    apply jac_hom_ext
    rw [Over.comp_left, Category.assoc, jacComp_hom_fst, Over.comp_left, Category.assoc,
      eta_left_fst]
    simp only [Over.pullback_map_left, pullback.lift_fst_assoc]
    rw [Category.assoc, eta_left_fst, ← Category.assoc, ← Category.assoc]
    congr 1
    have h₁ : (toUnit ((Over.pullback (specOf i)).obj (𝟙_ (Over (Spec (.of L)))))).left =
        pullback.snd _ _ := by
      simp
    rw [h₁, ← specOf_comp i, ← Category.assoc,
      ← (pullback.condition (f := (𝟙_ (Over (Spec (.of L)))).hom) (g := specOf i))]
    exact congrArg (· ≫ _) (Category.comp_id _).symm

/-- A chain of five composites (used for `glueIso_toCurve`). -/
private theorem comp_chain₁ {𝒞 : Type*} [Category 𝒞] {P Q R S' T U V : 𝒞} (a : P ⟶ Q) (w : Q ⟶ R)
    (s : R ⟶ S') (ci : S' ⟶ T) (t : T ⟶ U) (u : S' ⟶ V) (v : V ⟶ U) (m : R ⟶ V) (n : Q ⟶ V)
    (p : P ⟶ U) (r : U ⟶ V) (h₁ : ci ≫ t = u ≫ v) (h₂ : s ≫ u = m) (h₃ : w ≫ m = n)
    (h₄ : a ≫ n = p ≫ r) (h₅ : r ≫ v = 𝟙 _) : a ≫ w ≫ s ≫ ci ≫ t = p := by
  rw [h₁, reassoc_of% h₂, reassoc_of% h₃, reassoc_of% h₄, h₅, Category.comp_id]

/-- A chain of composites through the unit (used for `glueIso_basePoint`). -/
private theorem comp_chain₂ {𝒞 : Type*} [Category 𝒞] {P P' Q Q' R S U : 𝒞} (f : P ⟶ P') (g : P' ⟶ Q)
    (w : Q ⟶ Q') (s : Q' ⟶ R) (ci : S ≅ R) (b : P ⟶ S) (t : P ⟶ U) (u : U ⟶ P) (bp : U ⟶ R)
    (h₁ : f ≫ g = t ≫ u ≫ f ≫ g) (h₂ : b ≫ ci.hom = t ≫ bp) (h₃ : (u ≫ f ≫ g) ≫ w ≫ s = bp) :
    f ≫ g ≫ w ≫ s ≫ ci.inv = b := by
  rw [← Iso.eq_comp_inv] at h₂
  rw [h₂, ← h₃]
  calc f ≫ g ≫ w ≫ s ≫ ci.inv = (f ≫ g) ≫ w ≫ s ≫ ci.inv := by simp only [Category.assoc]
    _ = (t ≫ u ≫ f ≫ g) ≫ w ≫ s ≫ ci.inv := by rw [← h₁]
    _ = _ := by simp only [Category.assoc]

/-- The composite `(C_k)_Ω ≅ C_Ω ≅ C_N(x₁) ≅ C_N(z_Ω) ≅ (C_N(z))_Ω` from an isomorphism
`W : C_Ω ≅ C_N(x₁)` and a point `c` with `c ^ N = AJ_{x₁}(z_Ω)`. -/
def glueIso {k Ω : Type} [Field k] [Algebra K k] [Field Ω] [Algebra K Ω] (ik : k →ₐ[K] Ω)
    {X C : SmoothProjCurve K} (𝒥 : X.AbelJacobiSystem) {N : ℕ} (z : X.Point k)
    {x₁ : X.Point Ω} (W : C.baseChange Ω ≅ LocalCover.cover 𝒥 x₁ N)
    (c : 𝟙_ _ ⟶ (LocalCover.jac 𝒥 Ω).toOver)
    (hc : c ^ N = pointChange ik z ≫ LocalCover.abelEmbedding 𝒥 x₁) :
    (Over.pullback (specOf ik)).obj (C.baseChange k) ≅
      (Over.pullback (specOf ik)).obj (LocalCover.cover 𝒥 z N) :=
  bcComp ik C.toOver ≪≫ W ≪≫ shift 𝒥 x₁ (pointChange ik z) c hc ≪≫ (coverChange ik 𝒥 z N).symm

/-- The forward map of `glueIso`. -/
theorem glueIso_hom {k Ω : Type} [Field k] [Algebra K k] [Field Ω] [Algebra K Ω]
    (ik : k →ₐ[K] Ω) {X C : SmoothProjCurve K} (𝒥 : X.AbelJacobiSystem) {N : ℕ}
    (z : X.Point k) {x₁ : X.Point Ω} (W : C.baseChange Ω ≅ LocalCover.cover 𝒥 x₁ N)
    (c : 𝟙_ _ ⟶ (LocalCover.jac 𝒥 Ω).toOver)
    (hc : c ^ N = pointChange ik z ≫ LocalCover.abelEmbedding 𝒥 x₁) :
    (glueIso ik 𝒥 z W c hc).hom = (bcComp ik C.toOver).hom ≫ W.hom ≫
      shiftHom 𝒥 x₁ (pointChange ik z) c hc ≫ (coverChange ik 𝒥 z N).inv :=
  rfl

/-- The definition of `pointChange`. -/
theorem pointChange_eq {L L' : Type} [Field L] [Algebra K L] [Field L'] [Algebra K L']
    (i : L →ₐ[K] L') {X : SmoothProjCurve K} (y : X.Point L) :
    pointChange i y = unitChange i ≫ (Over.pullback (specOf i)).map y ≫ (bcComp i X.toOver).hom :=
  rfl

/-- `glueIso` lies over `X_Ω` when `W` lies over `X_Ω`. -/
theorem glueIso_toCurve {k Ω : Type} [Field k] [Algebra K k] [Field Ω] [Algebra K Ω]
    (ik : k →ₐ[K] Ω) {X C : SmoothProjCurve K} (𝒥 : X.AbelJacobiSystem) {N : ℕ}
    (z : X.Point k) {x₁ : X.Point Ω} (W : C.baseChange Ω ≅ LocalCover.cover 𝒥 x₁ N)
    (c : 𝟙_ _ ⟶ (LocalCover.jac 𝒥 Ω).toOver)
    (hc : c ^ N = pointChange ik z ≫ LocalCover.abelEmbedding 𝒥 x₁) (π : C.toOver ⟶ X.toOver)
    (hW : W.hom ≫ LocalCover.toCurve 𝒥 x₁ N = (baseChangeOver K Ω).map π) :
    (glueIso ik 𝒥 z W c hc).hom ≫ (Over.pullback (specOf ik)).map (LocalCover.toCurve 𝒥 z N) =
      (Over.pullback (specOf ik)).map ((baseChangeOver K k).map π) := by
  have h₁ : (coverChange ik 𝒥 z N).inv ≫
      (Over.pullback (specOf ik)).map (LocalCover.toCurve 𝒥 z N) =
        LocalCover.toCurve 𝒥 (pointChange ik z) N ≫ (bcComp ik X.toOver).inv := by
    rw [Iso.inv_comp_eq, coverChange_hom_toCurve_assoc, Iso.hom_inv_id, Category.comp_id]
  rw [glueIso_hom]
  simp only [Category.assoc]
  exact comp_chain₁ _ _ _ _ _ _ _ _ _ _ _ h₁ (shiftHom_toCurve _ _ _ _ _) hW
    (bcComp_naturality ik π).symm (Iso.hom_inv_id _)

/-- `glueIso` sends `z'` to the base point when `W ≫ shift` does so over `Ω`. -/
theorem glueIso_basePoint {k Ω : Type} [Field k] [Algebra K k] [Field Ω] [Algebra K Ω]
    (ik : k →ₐ[K] Ω) {X C : SmoothProjCurve K} (𝒥 : X.AbelJacobiSystem) {N : ℕ}
    (z : X.Point k) {x₁ : X.Point Ω} (W : C.baseChange Ω ≅ LocalCover.cover 𝒥 x₁ N)
    (c : 𝟙_ _ ⟶ (LocalCover.jac 𝒥 Ω).toOver)
    (hc : c ^ N = pointChange ik z ≫ LocalCover.abelEmbedding 𝒥 x₁) (z' : C.Point k)
    (hpt : pointChange ik z' ≫ W.hom ≫ shiftHom 𝒥 x₁ (pointChange ik z) c hc =
      LocalCover.basePoint 𝒥 (pointChange ik z) N) :
    (Over.pullback (specOf ik)).map z' ≫ (glueIso ik 𝒥 z W c hc).hom =
      (Over.pullback (specOf ik)).map (LocalCover.basePoint 𝒥 z N) := by
  rw [glueIso_hom]
  exact comp_chain₂ _ _ _ _ _ _ _ _ _ (map_bcComp_eq_toUnit ik z')
    (map_basePoint_coverChange ik 𝒥 z N) hpt

/-- **A pointed isomorphism over `k̄`** from a description over `K̄`. Let `C → X` be curves over
`K`, `e₀ : C_{K̄} ≅ X_{K̄} ×_{J,[N]} J` over `X_{K̄}` for the Abel map at `x₀ ∈ X(K̄)`, and
`z' ∈ C(k)` over `z ∈ X(k)`. Then over an algebraic closure `k̄` of `k`, `C_k` and the local cover
`X_k ×_{J,[N]} J` at `z` become isomorphic over `X_{k̄}`, by an isomorphism sending `z'` to `o_N`.
Choose `K̄ → k̄`; `e₀` gives `C_{k̄} ≅` the local cover at the image `x₁` of `x₀` (`coverChange`),
and translating by the image `c` of `z'` in `J` moves it to the local cover at `z` (`shift`). -/
theorem exists_iso_algebraicClosure_of_iso {k Ω : Type} [Field k] [Algebra K k] [Field Ω]
    [Algebra K Ω] (ik : k →ₐ[K] Ω) (iK : AlgebraicClosure K →ₐ[K] Ω)
    {X C : SmoothProjCurve K} (𝒥 : X.AbelJacobiSystem) (π : C.toOver ⟶ X.toOver) (N : ℕ)
    (x₀ : X.Point (AlgebraicClosure K))
    (e₀ : C.baseChange (AlgebraicClosure K) ≅ LocalCover.cover 𝒥 x₀ N)
    (he₀ : e₀.hom ≫ LocalCover.toCurve 𝒥 x₀ N = (baseChangeOver K _).map π)
    (z : X.Point k) (z' : C.Point k) (hz : z' ≫ (baseChangeOver K k).map π = z) :
    ∃ E : (Over.pullback (specOf ik)).obj (C.baseChange k) ≅
        (Over.pullback (specOf ik)).obj (LocalCover.cover 𝒥 z N),
      E.hom ≫ (Over.pullback (specOf ik)).map (LocalCover.toCurve 𝒥 z N) =
          (Over.pullback (specOf ik)).map ((baseChangeOver K k).map π) ∧
        (Over.pullback (specOf ik)).map z' ≫ E.hom =
          (Over.pullback (specOf ik)).map (LocalCover.basePoint 𝒥 z N) := by
  obtain ⟨W, hW⟩ : ∃ W : C.baseChange Ω ≅ LocalCover.cover 𝒥 (pointChange iK x₀) N,
      W.hom ≫ LocalCover.toCurve 𝒥 (pointChange iK x₀) N = (baseChangeOver K _).map π := by
    refine ⟨(bcComp iK C.toOver).symm ≪≫ (Over.pullback (specOf iK)).mapIso e₀ ≪≫
      coverChange iK 𝒥 x₀ N, ?_⟩
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc]
    rw [coverChange_hom_toCurve, ← Functor.map_comp_assoc, he₀, bcComp_naturality,
      Iso.inv_hom_id_assoc]
  have hz' : pointChange ik z' ≫ (baseChangeOver K _).map π = pointChange ik z := by
    rw [pointChange_comp, hz]
  obtain ⟨c, hcd⟩ : ∃ c, c = pointChange ik z' ≫ W.hom ≫ LocalCover.toJac 𝒥 (pointChange iK x₀) N :=
    ⟨_, rfl⟩
  have hc : c ^ N = pointChange ik z ≫ LocalCover.abelEmbedding 𝒥 (pointChange iK x₀) := by
    rw [hcd, ← MonObj.comp_pow, ← MonObj.comp_pow, ← LocalCover.comp_mulMap,
      ← LocalCover.toCurve_abelEmbedding, reassoc_of% hW, reassoc_of% hz']
  have hpt : pointChange ik z' ≫ W.hom ≫ shiftHom 𝒥 (pointChange iK x₀) (pointChange ik z) c hc =
      LocalCover.basePoint 𝒥 (pointChange ik z) N := by
    refine LocalCover.hom_ext 𝒥 _ ?_ ?_
    · rw [Category.assoc, Category.assoc, shiftHom_toCurve, hW, hz',
        LocalCover.basePoint_toCurve]
    · rw [Category.assoc, Category.assoc, shiftHom_toJac, MonObj.comp_mul,
        MonObj.comp_mul, GrpObj.comp_inv, GrpObj.comp_inv, ← Category.assoc W.hom (toUnit _),
        comp_toUnit, ← Category.assoc (pointChange ik z') (toUnit _), comp_toUnit, toUnit_unit,
        Category.id_comp, LocalCover.basePoint_toJac, ← hcd, mul_inv_cancel, Hom.one_def,
        toUnit_unit, Category.id_comp]
  exact ⟨glueIso ik 𝒥 z W c hc, glueIso_toCurve ik 𝒥 z W c hc π hW,
    glueIso_basePoint ik 𝒥 z W c hc z' hpt⟩

end PointedChange

/-! ### Descent from an algebraic closure -/

section Descent

variable {k : Type} [Field k] [CharZero k]

local notation "k̄" => AlgebraicClosure k
local notation "sk̄" => Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k)))

omit [CharZero k] in
/-- Base change to `k̄` is faithful: `Y_{k̄} → Y` is faithfully flat and quasi-compact, hence an
epimorphism. -/
theorem baseChange_map_injective {Y Z : Over (Spec (.of k))} {g₁ g₂ : Y ⟶ Z}
    (h : (Over.pullback sk̄).map g₁ = (Over.pullback sk̄).map g₂) : g₁ = g₂ := by
  have : Flat sk̄ := inferInstance
  have : Surjective sk̄ := inferInstance
  have : QuasiCompact sk̄ := inferInstance
  have : Epi (pullback.fst Y.hom sk̄) := inferInstance
  ext1
  rw [← cancel_epi (pullback.fst Y.hom sk̄)]
  have h' := congrArg (fun g ↦ g.left ≫ pullback.fst Z.hom sk̄) h
  simpa only [Over.pullback_map_left, pullback.lift_fst] using h'

section GaloisConj

variable {L : Type} [Field L] [Algebra k L]

local notation "sL" => Spec.map (CommRingCat.ofHom (algebraMap k L))

omit [CharZero k] in
@[reassoc]
theorem galoisConj_naturality {Y Z : Over (Spec (.of k))} (f : Y ⟶ Z) (σ : L ≃ₐ[k] L) :
    Standard.galoisConj Y σ ≫ ((Over.pullback sL).map f).left =
      ((Over.pullback sL).map f).left ≫ Standard.galoisConj Z σ := by
  apply pullback.hom_ext
  · simp only [Standard.galoisConj, Over.pullback_map_left, Category.assoc, pullback.lift_fst,
      pullback.lift_fst_assoc, Category.comp_id]
  · simp only [Standard.galoisConj, Over.pullback_map_left, Category.assoc, pullback.lift_snd,
      pullback.lift_snd_assoc]

omit [CharZero k] in
theorem spec_galois_inv (σ : L ≃ₐ[k] L) :
    Spec.map (CommRingCat.ofHom (σ : L →+* L)) ≫
      Spec.map (CommRingCat.ofHom ((σ⁻¹ : L ≃ₐ[k] L) : L →+* L)) = 𝟙 _ := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← Spec.map_id]
  congr 2
  ext x
  exact σ.apply_symm_apply x

omit [CharZero k] in
theorem galoisConj_inv (Y : Over (Spec (.of k))) (σ : L ≃ₐ[k] L) :
    Standard.galoisConj Y σ ≫ Standard.galoisConj Y σ⁻¹ = 𝟙 _ := by
  apply pullback.hom_ext
  · simp only [Standard.galoisConj, Category.assoc, pullback.lift_fst, Category.comp_id,
      Category.id_comp]
  · simp only [Standard.galoisConj, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc,
      Category.id_comp, spec_galois_inv, Category.comp_id]

omit [CharZero k] in
theorem galoisConj_inv' (Y : Over (Spec (.of k))) (σ : L ≃ₐ[k] L) :
    Standard.galoisConj Y σ⁻¹ ≫ Standard.galoisConj Y σ = 𝟙 _ := by
  simpa using galoisConj_inv Y σ⁻¹

/-- The `L`-point of `Y_L` given by a `k`-point of `Y`. -/
def pointBar {Y : Over (Spec (.of k))} (y : 𝟙_ _ ⟶ Y) :
    Spec (.of L) ⟶ ((Over.pullback sL).obj Y).left :=
  pullback.lift sL (𝟙 _) (by simp) ≫ ((Over.pullback sL).map y).left

omit [CharZero k] in
theorem pointBar_galoisConj {Y : Over (Spec (.of k))} (y : 𝟙_ _ ⟶ Y) (σ : L ≃ₐ[k] L) :
    pointBar y ≫ Standard.galoisConj Y σ =
      Spec.map (CommRingCat.ofHom (σ : L →+* L)) ≫ pointBar y := by
  rw [pointBar, Category.assoc, ← galoisConj_naturality, ← Category.assoc, ← Category.assoc]
  congr 1
  apply pullback.hom_ext
  · simp only [Standard.galoisConj, Category.assoc, pullback.lift_fst, Category.comp_id]
    exact (Standard.spec_map_galois_comp σ).symm
  · simp only [Standard.galoisConj, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc,
      Category.comp_id, Category.id_comp]

omit [CharZero k] in
theorem isPullback_baseChange_map {S Z : Over (Spec (.of k))} (q : Z ⟶ S) :
    IsPullback (pullback.fst Z.hom sL) ((Over.pullback sL).map q).left q.left
      (pullback.fst S.hom sL) := by
  refine IsPullback.of_bot (v₂₁ := pullback.snd S.hom sL) (v₂₂ := S.hom) (h₃₁ := sL) ?_ ?_
    (IsPullback.of_hasPullback S.hom sL)
  · have h₁ : ((Over.pullback sL).map q).left ≫ pullback.snd S.hom sL = pullback.snd Z.hom sL :=
      Over.w ((Over.pullback sL).map q)
    have h₂ : q.left ≫ S.hom = Z.hom := Over.w q
    rw [h₁, h₂]
    exact IsPullback.of_hasPullback Z.hom sL
  · simp only [Over.pullback_map_left, pullback.lift_fst]

end GaloisConj

/-- **Pointed descent from `k̄`** (draft §5, splitglobal.tex l.18–19: "The unique pointed geometric
isomorphism of the covers thus descends"). Let `Y → S` and `Z → S` be schemes over `S` over `k`,
`Z → S` étale and separated, `Y_{k̄}` connected, and `y ∈ Y(k)`, `w ∈ Z(k)`. An isomorphism
`Y_{k̄} ≅ Z_{k̄}` over `S_{k̄}` sending `y` to `w` descends to an isomorphism `Y ≅ Z` over `S`
sending `y` to `w`. Its Galois conjugates are again such isomorphisms, so they agree with it by
rigidity (`eq_of_etale_of_connected`), and it descends
(`Standard.exists_galoisDescent_hom_of_isGalois`). -/
theorem exists_iso_of_algebraicClosure {S Y Z : Over (Spec (.of k))}
    [QuasiCompact Y.hom] [QuasiSeparated Y.hom] [LocallyOfFinitePresentation Y.hom]
    [QuasiCompact Z.hom] [QuasiSeparated Z.hom] [LocallyOfFinitePresentation Z.hom]
    (p : Y ⟶ S) (q : Z ⟶ S) [Etale q.left] [IsSeparated q.left]
    [ConnectedSpace ((Over.pullback sk̄).obj Y).left]
    (y : 𝟙_ _ ⟶ Y) (w : 𝟙_ _ ⟶ Z) (E : (Over.pullback sk̄).obj Y ≅ (Over.pullback sk̄).obj Z)
    (hE : E.hom ≫ (Over.pullback sk̄).map q = (Over.pullback sk̄).map p)
    (hEy : (Over.pullback sk̄).map y ≫ E.hom = (Over.pullback sk̄).map w) :
    ∃ e : Y ≅ Z, e.hom ≫ q = p ∧ y ≫ e.hom = w := by
  have : Etale ((Over.pullback sk̄).map q).left :=
    MorphismProperty.of_isPullback (isPullback_baseChange_map q) ‹_›
  have : IsSeparated ((Over.pullback sk̄).map q).left :=
    MorphismProperty.of_isPullback (isPullback_baseChange_map q) ‹_›
  have : Nonempty (Spec (.of k̄)) := inferInstance
  have hE' : E.hom.left ≫ ((Over.pullback sk̄).map q).left = ((Over.pullback sk̄).map p).left := by
    rw [← Over.comp_left, hE]
  have hEy' : pointBar y ≫ E.hom.left = pointBar (L := k̄) w := by
    rw [pointBar, pointBar, Category.assoc, ← Over.comp_left, hEy]
  -- `E` commutes with the Galois action, by rigidity
  have hinv : ∀ σ : k̄ ≃ₐ[k] k̄, Standard.galoisConj Y σ ≫ E.hom.left =
      E.hom.left ≫ Standard.galoisConj Z σ := by
    intro σ
    have key : Standard.galoisConj Y σ ≫ E.hom.left ≫ Standard.galoisConj Z σ⁻¹ = E.hom.left := by
      refine eq_of_etale_of_connected ((Over.pullback sk̄).map q).left _ _ ?_ (pointBar y) ?_
      · rw [Category.assoc, Category.assoc, galoisConj_naturality, reassoc_of% hE',
          galoisConj_naturality_assoc, galoisConj_inv, Category.comp_id, hE']
      · rw [reassoc_of% pointBar_galoisConj, reassoc_of% hEy', pointBar_galoisConj,
          ← Category.assoc, spec_galois_inv, Category.id_comp, hEy']
    calc Standard.galoisConj Y σ ≫ E.hom.left
        = (Standard.galoisConj Y σ ≫ E.hom.left ≫ Standard.galoisConj Z σ⁻¹) ≫
            Standard.galoisConj Z σ := by
          rw [Category.assoc, Category.assoc, galoisConj_inv', Category.comp_id]
      _ = E.hom.left ≫ Standard.galoisConj Z σ := by rw [key]
  have hinv' : ∀ σ : k̄ ≃ₐ[k] k̄, Standard.galoisConj Z σ ≫ E.inv.left =
      E.inv.left ≫ Standard.galoisConj Y σ := by
    intro σ
    have h₁ : E.inv.left ≫ E.hom.left = 𝟙 _ := by rw [← Over.comp_left, E.inv_hom_id]; rfl
    have h₂ : E.hom.left ≫ E.inv.left = 𝟙 _ := by rw [← Over.comp_left, E.hom_inv_id]; rfl
    calc Standard.galoisConj Z σ ≫ E.inv.left
        = E.inv.left ≫ (E.hom.left ≫ Standard.galoisConj Z σ) ≫ E.inv.left := by
          rw [← Category.assoc, ← Category.assoc, h₁, Category.id_comp]
      _ = E.inv.left ≫ Standard.galoisConj Y σ := by
          rw [← hinv, Category.assoc, h₂, Category.comp_id]
  obtain ⟨g, hg⟩ := Standard.exists_galoisDescent_hom_of_isGalois Y Z E.hom hinv
  obtain ⟨g', hg'⟩ := Standard.exists_galoisDescent_hom_of_isGalois Z Y E.inv hinv'
  refine ⟨⟨g, g', ?_, ?_⟩, ?_, ?_⟩
  · apply baseChange_map_injective
    rw [Functor.map_comp, hg, hg', E.hom_inv_id, CategoryTheory.Functor.map_id]
  · apply baseChange_map_injective
    rw [Functor.map_comp, hg, hg', E.inv_hom_id, CategoryTheory.Functor.map_id]
  · apply baseChange_map_injective
    rw [Functor.map_comp, hg, hE]
  · apply baseChange_map_injective
    rw [Functor.map_comp, hg, hEy]

end Descent

end MetroLocal

open MetroLocal

namespace CoverTower

variable {F : Type} [Field F] [Algebra K F] {f : GK K F → Pi1 K F} {p : ℕ} [Fact p.Prime]
  (𝒞 : CoverTower f p) {k : Type} [Field k] [Algebra K k]

local notation "k̄" => AlgebraicClosure k
local notation "sk̄" => Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k)))

/-- **The pointed isomorphism over `k̄`** (draft §5, splitglobal.tex l.15–19). Over an algebraic
closure `k̄` of `k`, the base change of `C_{n,k}` is isomorphic to the base change of the local
cover `C_n^{loc}` at `z`, over `X_{k̄}` and by an isomorphism sending `z'` to `o_n`.

Over `K̄` the cover `C_n → X` is the pullback of `[p^n]` by the Abel map at a point `x₀`
(`Standard.exists_iso_cover_of_coverField`). Choose `K̄ → k̄` over `K`; base change carries this
description to `k̄` (`coverChange`). If `c` is the image of `z'` in `J`, then `c ^ {p^n}` is the
class of `z` based at `x₀`, and `(x, u) ↦ (x, u c⁻¹)` identifies the pullback at `x₀` with the one
at `z` (`shift`), sending `z'` to `(z, 0)`. -/
theorem exists_iso_algebraicClosure [CharZero K] (hF : IsCurveFunctionField K F)
    (hcont : Continuous f) (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h n, f (g * h) * (f g * f h)⁻¹ ∈ abelianLevel K F p n)
    {z : SAV.spec K k ⟶ 𝒞.X.toOver} {n : ℕ} {z' : SAV.spec K k ⟶ (𝒞.C n).toOver}
    (hz : z' ≫ 𝒞.π n = z) :
    ∃ E : (Over.pullback sk̄).obj ((𝒞.C n).baseChange k) ≅
        (Over.pullback sk̄).obj (LocalCover.level 𝒞.𝒥X (specPoint z) 1 p n),
      E.hom ≫ (Over.pullback sk̄).map (LocalCover.toCurve 𝒞.𝒥X (specPoint z) _) =
          (Over.pullback sk̄).map ((baseChangeOver K k).map (𝒞.π n)) ∧
        (Over.pullback sk̄).map (specPoint z') ≫ E.hom =
          (Over.pullback sk̄).map (LocalCover.basePoint 𝒞.𝒥X (specPoint z) _) := by
  obtain ⟨e₀, he₀⟩ := Standard.exists_iso_cover_of_coverField hF f hcont hres p n
    (fun g h ↦ hab g h n) 𝒞.X 𝒞.ηX ⟨𝒞.flat_ηX, 𝒞.mono_ηX⟩ 𝒞.𝒥X (𝒞.C n) (𝒞.ηC n)
    ⟨𝒞.flat_ηC n, 𝒞.mono_ηC n⟩ (𝒞.π n) (𝒞.ηC_π n) 𝒞.x₀
  have hz' : specPoint z' ≫ (baseChangeOver K k).map (𝒞.π n) = specPoint z := by
    rw [specPoint_comp, hz]
  unfold LocalCover.level
  rw [one_mul]
  exact exists_iso_algebraicClosure_of_iso (IsScalarTower.toAlgHom K k k̄)
    (IsAlgClosed.lift (M := k̄)) 𝒞.𝒥X (𝒞.π n) (p ^ n) 𝒞.x₀ e₀ he₀ _ _ hz'

/-- **The global cover over `k` is the local cover** (draft §5 l.15–20). Let `z : Spec k → X`
have a lift `z' : Spec k → C_n`. Then there is exactly one isomorphism `C_{n,k} ≅ C_n^{loc}`
over `X_k` that sends `z'` to `o_n = (z, 0)`, where `C_n^{loc} = X_k ×_{J,[p^n]} J` is the local
cover of §2 at `z`.

Over `K̄`, `C_n → X` is the étale cover with group `Δ/Δ_n = J[p^n]` (`CoverTower.nonempty`), and
`φ_n` with `p^n φ_n = AJ_{x₀} ∘ π_n` and `φ_n ∘ τ_n(t) = φ_n + t` makes it a `J[p^n]`-torsor
over `X`. Since `AJ_z = AJ_{x₀} - AJ_{x₀}(z)`, the map `(π_n, φ_n - φ_n(z'))` is an isomorphism
of torsors onto the pullback of `[p^n]` by `AJ_z`, and it sends `z'` to `(z, 0)`. A pointed
isomorphism of connected étale covers is unique, so it commutes with `Gal(k̄/k)` because `z'` is
rational, and descends to `k`. -/
theorem existsUnique_localCoverIso [CharZero K] (hF : IsCurveFunctionField K F)
    (hcont : Continuous f) (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h n, f (g * h) * (f g * f h)⁻¹ ∈ abelianLevel K F p n)
    {z : SAV.spec K k ⟶ 𝒞.X.toOver} {n : ℕ} {z' : SAV.spec K k ⟶ (𝒞.C n).toOver}
    (hz : z' ≫ 𝒞.π n = z) :
    ∃! e : (𝒞.C n).baseChange k ≅ LocalCover.level 𝒞.𝒥X (specPoint z) 1 p n,
      e.hom ≫ LocalCover.toCurve 𝒞.𝒥X (specPoint z) _ = (baseChangeOver K k).map (𝒞.π n) ∧
        specPoint z' ≫ e.hom = LocalCover.basePoint 𝒞.𝒥X (specPoint z) _ := by
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap K k).injective
  have hN : 0 < 1 * p ^ n := by
    have := (Fact.out : p.Prime).pos
    positivity
  have : Etale (LocalCover.toCurve 𝒞.𝒥X (specPoint z) (1 * p ^ n)).left :=
    LocalCover.etale_toCurve _ _ hN
  have : IsFinite (LocalCover.toCurve 𝒞.𝒥X (specPoint z) (1 * p ^ n)).left :=
    LocalCover.isFinite_toCurve _ _ hN
  have : GeometricallyConnected ((𝒞.C n).baseChange k).hom :=
    inferInstanceAs (GeometricallyConnected (pullback.snd (𝒞.C n).toOver.hom _))
  obtain ⟨e, he₁, he₂⟩ : ∃ e : (𝒞.C n).baseChange k ≅ LocalCover.level 𝒞.𝒥X (specPoint z) 1 p n,
      e.hom ≫ LocalCover.toCurve 𝒞.𝒥X (specPoint z) _ = (baseChangeOver K k).map (𝒞.π n) ∧
        specPoint z' ≫ e.hom = LocalCover.basePoint 𝒞.𝒥X (specPoint z) _ := by
    let Y := 𝒞.X.baseChangeModel k
    have : Smooth (𝒞.X.baseChange k).hom := Y.smooth
    have : IsProper (𝒞.X.baseChange k).hom := Y.proper
    have : Smooth (LocalCover.level 𝒞.𝒥X (specPoint z) 1 p n).hom := by
      rw [← LocalCover.toCurve_left_comp]
      infer_instance
    have : IsProper (LocalCover.level 𝒞.𝒥X (specPoint z) 1 p n).hom := by
      rw [← LocalCover.toCurve_left_comp]
      infer_instance
    have : IsProper ((𝒞.C n).baseChange k).hom :=
      inferInstanceAs (IsProper (pullback.snd (𝒞.C n).toOver.hom _))
    have : Smooth ((𝒞.C n).baseChange k).hom :=
      inferInstanceAs (Smooth (pullback.snd (𝒞.C n).toOver.hom _))
    have : GeometricallyConnected ((Over.pullback sk̄).obj ((𝒞.C n).baseChange k)).hom :=
      inferInstanceAs (GeometricallyConnected (pullback.snd ((𝒞.C n).baseChange k).hom _))
    have : ConnectedSpace ((Over.pullback sk̄).obj ((𝒞.C n).baseChange k)).left :=
      GeometricallyConnected.connectedSpace_of_subsingleton
        (f := ((Over.pullback sk̄).obj ((𝒞.C n).baseChange k)).hom)
    obtain ⟨E, hE, hEy⟩ := 𝒞.exists_iso_algebraicClosure hF hcont hres hab hz
    exact exists_iso_of_algebraicClosure _ _ _ _ E hE hEy
  refine ⟨e, ⟨he₁, he₂⟩, fun e' ⟨h₁, h₂⟩ ↦ Iso.ext (Over.OverMorphism.ext ?_)⟩
  have : ConnectedSpace ((𝒞.C n).baseChange k).left :=
    GeometricallyConnected.connectedSpace_of_subsingleton (f := ((𝒞.C n).baseChange k).hom)
  have : Nonempty (𝟙_ (Over (Spec (.of k)))).left := inferInstanceAs (Nonempty (Spec (.of k)))
  exact eq_of_etale_of_connected (LocalCover.toCurve 𝒞.𝒥X (specPoint z) (1 * p ^ n)).left _ _
    (by rw [← Over.comp_left, ← Over.comp_left, h₁, he₁]) (specPoint z').left
    (by rw [← Over.comp_left, ← Over.comp_left, h₂, he₂])

/-- **The identifications are compatible over all levels** (draft §5 l.19–20). Take lifts
`z'_n`, `z'_b` of `z` and a map `g : C_n → C_b` over `X` with `g(z'_n) = z'_b`. Then the pointed
isomorphisms of `existsUnique_localCoverIso` turn `g` into `π_{nb} : (x, u) ↦ (x, [p^{n-b}] u)`.
Both maps `C_{n,k} → C_b^{loc}` lie over `X_k` and send `z'_n` to `o_b`. The target is étale over
`X_k` and `C_{n,k}` is connected, so they agree. -/
theorem localCoverIso_comp [CharZero K] {z : SAV.spec K k ⟶ 𝒞.X.toOver} {b n : ℕ} (hbn : b ≤ n)
    {zb : SAV.spec K k ⟶ (𝒞.C b).toOver} {zn : SAV.spec K k ⟶ (𝒞.C n).toOver}
    (g : (𝒞.C n).toOver ⟶ (𝒞.C b).toOver) (hg : g ≫ 𝒞.π b = 𝒞.π n) (hgz : zn ≫ g = zb)
    (eb : (𝒞.C b).baseChange k ≅ LocalCover.level 𝒞.𝒥X (specPoint z) 1 p b)
    (heb : eb.hom ≫ LocalCover.toCurve 𝒞.𝒥X (specPoint z) _ = (baseChangeOver K k).map (𝒞.π b))
    (heb' : specPoint zb ≫ eb.hom = LocalCover.basePoint 𝒞.𝒥X (specPoint z) _)
    (en : (𝒞.C n).baseChange k ≅ LocalCover.level 𝒞.𝒥X (specPoint z) 1 p n)
    (hen : en.hom ≫ LocalCover.toCurve 𝒞.𝒥X (specPoint z) _ = (baseChangeOver K k).map (𝒞.π n))
    (hen' : specPoint zn ≫ en.hom = LocalCover.basePoint 𝒞.𝒥X (specPoint z) _) :
    en.hom ≫ LocalCover.levelMap 𝒞.𝒥X (specPoint z) 1 p hbn =
      (baseChangeOver K k).map g ≫ eb.hom := by
  sorry

end CoverTower

end SectionConjecture
