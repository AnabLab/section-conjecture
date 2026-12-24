import SectionConjecture.Foundations.JacobianPushforward

/-!
# Base change of an Abel–Jacobi system

Work item #822, for the last step of Theorem 5.1 (#719). Theorem 5.1 has the Jacobians `J_n` of
the covers `C_n` over the number field `K`, while Theorem 4.3 (`thm:splitnorm`) is about curves
over a completion `k = K_v`, with any coherent system of Abel–Jacobi maps on them. This file
passes from `K` to a field extension `L/K`.

* `SmoothProjCurve.baseChangeCurve X L`: the curve `X_L` over `L`;
* `AbelJacobiSystem.baseChange 𝒥 L`: an `AbelJacobiSystem` on `X_L` whose Jacobian is `J_L`
  (`baseChange_J`). Over a field `M/L`, its Abel–Jacobi map at `y` is that of `𝒥` over `M`, at
  the image of `y` in `X_M`, transported along `(X_L)_M ≅ X_M` and `(J_L)_M ≅ J_M`
  (`baseChange_abelJacobi`);
* `AbelJacobiSystem.pushforward_baseChange`: `π_*` commutes with base change, that is,
  `(π_L)_* = (π_*)_L`.

The Albanese property over `M/L` is the one `𝒥` has over `M`, so no further input is needed.
-/

noncomputable section

namespace SectionConjecture

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.AbelianVariety
open scoped CategoryTheory.MonObj CategoryTheory.Obj

/-! ### Projections of a base change -/

section Projections

variable {K L L' : Type} [Field K] [Field L] [Algebra K L] [Field L'] [Algebra K L']

local notation "sL" => Spec.map (CommRingCat.ofHom (algebraMap K L))

variable (L) in
/-- The projection `W_L → W` of schemes. -/
abbrev bcFst (W : Over (Spec (.of K))) : ((baseChangeOver K L).obj W).left ⟶ W.left :=
  pullback.fst W.hom sL

/-- The projection `W_L → W` is natural in `W`. -/
@[reassoc]
theorem bcFst_map {W V : Over (Spec (.of K))} (f : W ⟶ V) :
    ((baseChangeOver K L).map f).left ≫ bcFst L V = bcFst L W ≫ f.left :=
  pullback_map_left_fst f

/-- The square `W_L → W → Spec K`, `W_L → Spec L → Spec K` commutes. -/
@[reassoc]
theorem bcFst_hom (W : Over (Spec (.of K))) :
    bcFst L W ≫ W.hom = ((baseChangeOver K L).obj W).hom ≫ sL :=
  pullback.condition

/-- Morphisms into `W_L` are determined by their projections to `W` and to `Spec L`. -/
theorem bc_ext {W : Over (Spec (.of K))} {T : Scheme} {u v : T ⟶ ((baseChangeOver K L).obj W).left}
    (h₁ : u ≫ bcFst L W = v ≫ bcFst L W)
    (h₂ : u ≫ ((baseChangeOver K L).obj W).hom = v ≫ ((baseChangeOver K L).obj W).hom) :
    u = v :=
  pullback.hom_ext h₁ h₂

/-- The projection `W_{L'} → W_L` lies over `W`. -/
@[reassoc]
theorem baseChangeProj_bcFst (W : Over (Spec (.of K))) (i : L →ₐ[K] L') :
    SmoothProjCurve.baseChangeProj W i ≫ bcFst L W = bcFst L' W := by
  simp only [SmoothProjCurve.baseChangeProj, pullback.map, pullback.lift_fst, Category.comp_id]

/-- The projection `W_{L'} → W_L` lies over `Spec L' → Spec L`. -/
@[reassoc]
theorem baseChangeProj_hom (W : Over (Spec (.of K))) (i : L →ₐ[K] L') :
    SmoothProjCurve.baseChangeProj W i ≫ ((baseChangeOver K L).obj W).hom =
      ((baseChangeOver K L').obj W).hom ≫ Spec.map (CommRingCat.ofHom i.toRingHom) := by
  simp only [SmoothProjCurve.baseChangeProj, pullback.map]
  exact pullback.lift_snd _ _ _

/-- `Spec L' → Spec L → Spec K` is `Spec L' → Spec K`, along a `K`-algebra map `L → L'`. -/
@[reassoc]
theorem spec_algHom_comp (i : L →ₐ[K] L') :
    Spec.map (CommRingCat.ofHom i.toRingHom) ≫ sL =
      Spec.map (CommRingCat.ofHom (algebraMap K L')) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  exact i.comp_algebraMap

/-- Morphisms into `B_L` are determined by their projections to `B` and to `Spec L`. -/
theorem av_ext {B : AbelianVariety K} {T : Scheme} {u v : T ⟶ (B.baseChange L).toOver.left}
    (h₁ : u ≫ SmoothProjCurve.baseChangeFst B L = v ≫ SmoothProjCurve.baseChangeFst B L)
    (h₂ : u ≫ (B.baseChange L).toOver.hom = v ≫ (B.baseChange L).toOver.hom) : u = v :=
  pullback.hom_ext h₁ h₂

/-- A morphism into `B_L` over `L`, projected to `B` and then to `Spec K`. -/
@[reassoc]
theorem left_baseChangeFst_hom {B : AbelianVariety K} {T : Over (Spec (.of L))}
    (a : T ⟶ (B.baseChange L).toOver) :
    a.left ≫ SmoothProjCurve.baseChangeFst B L ≫ B.toOver.hom = T.hom ≫ sL := by
  rw [show SmoothProjCurve.baseChangeFst B L ≫ B.toOver.hom =
    (B.baseChange L).toOver.hom ≫ sL from pullback.condition, ← Category.assoc, Over.w a]

/-- The base change of a homomorphism, projected to the target. -/
@[reassoc]
theorem toOverHom_baseChange_fst {A B : AbelianVariety K} (g : A ⟶ B) :
    (Hom.toOverHom (Hom.baseChange g L)).left ≫ SmoothProjCurve.baseChangeFst B L =
      SmoothProjCurve.baseChangeFst A L ≫ (Hom.toOverHom g).left := by
  have h : (toBCHom (Hom.baseChange g L)).left ≫ pullback.fst B.toOver.hom sL =
      pullback.fst A.toOver.hom sL ≫ (Hom.toOverHom g).left := by
    simp only [toBCHom_baseChange]
    exact pullback_map_left_fst _
  exact h

/-- The identity of `B_L`, projected to `B`, is the identity of `B` over `Spec L`. -/
theorem unit_left_fst (B : AbelianVariety K) :
    η[(B.baseChange L).toOver].left ≫ SmoothProjCurve.baseChangeFst B L =
      sL ≫ η[B.toOver].left := by
  have hε : (Functor.LaxMonoidal.ε (Over.pullback sL)).left ≫
      pullback.fst (𝟙_ (Over (Spec (.of K)))).hom sL = sL := by
    rw [Over.ε_pullback_left, IsIso.inv_comp_eq]
    exact (Category.comp_id _).symm.trans pullback.condition
  have h : η[(B.baseChange L).toOver] = _ := unitBC_eq (L := L) B
  rw [h]
  change ((Functor.LaxMonoidal.ε (Over.pullback sL)) ≫
    (Over.pullback sL).map η[B.toOver]).left ≫ pullback.fst B.toOver.hom sL = _
  rw [Over.comp_left, Category.assoc, pullback_map_left_fst, ← Category.assoc, hε]

end Projections

/-! ### Base change in a tower of fields -/

section Tower

variable {K L M : Type} [Field K] [Field L] [Algebra K L] [Field M] [Algebra L M] [Algebra K M]
  [IsScalarTower K L M]

local notation "sL" => Spec.map (CommRingCat.ofHom (algebraMap K L))
local notation "sM" => Spec.map (CommRingCat.ofHom (algebraMap K M))
local notation "sLM" => Spec.map (CommRingCat.ofHom (algebraMap L M))

variable (K L M) in
/-- `Spec M → Spec L → Spec K` is `Spec M → Spec K`. -/
@[reassoc]
theorem spec_tower : sLM ≫ sL = sM := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]

variable (L M) in
/-- `(W_L)_M` is the fibre product of `W` and `Spec M` over `Spec K`. -/
theorem isPullback_tower (W : Over (Spec (.of K))) :
    IsPullback (bcFst M ((baseChangeOver K L).obj W) ≫ bcFst L W)
      ((baseChangeOver L M).obj ((baseChangeOver K L).obj W)).hom W.hom sM := by
  have h := (IsPullback.of_hasPullback (pullback.snd W.hom sL) sLM).paste_horiz
    (IsPullback.of_hasPullback W.hom sL)
  rw [spec_tower] at h
  exact h

variable (L M) in
/-- The isomorphism `(W_L)_M ≅ W_M` over `Spec M`. -/
def towerIso (W : Over (Spec (.of K))) :
    (baseChangeOver L M).obj ((baseChangeOver K L).obj W) ≅ (baseChangeOver K M).obj W :=
  Over.isoMk (isPullback_tower L M W).isoPullback (isPullback_tower L M W).isoPullback_hom_snd

/-- `towerIso` lies over `W`. -/
@[reassoc (attr := simp)]
theorem towerIso_hom_fst (W : Over (Spec (.of K))) :
    (towerIso L M W).hom.left ≫ bcFst M W = bcFst M ((baseChangeOver K L).obj W) ≫ bcFst L W :=
  (isPullback_tower L M W).isoPullback_hom_fst

/-- `towerIso` lies over `Spec M`. -/
@[reassoc (attr := simp)]
theorem towerIso_hom_hom (W : Over (Spec (.of K))) :
    (towerIso L M W).hom.left ≫ ((baseChangeOver K M).obj W).hom =
      ((baseChangeOver L M).obj ((baseChangeOver K L).obj W)).hom :=
  Over.w (towerIso L M W).hom

/-- The inverse of `towerIso` lies over `W`. -/
@[reassoc (attr := simp)]
theorem towerIso_inv_fst (W : Over (Spec (.of K))) :
    (towerIso L M W).inv.left ≫ bcFst M ((baseChangeOver K L).obj W) ≫ bcFst L W =
      bcFst M W := by
  rw [← towerIso_hom_fst, ← Category.assoc, ← Over.comp_left, Iso.inv_hom_id, Over.id_left,
    Category.id_comp]

/-- `towerIso` is natural in `W`. -/
@[reassoc]
theorem towerIso_hom_naturality {W V : Over (Spec (.of K))} (f : W ⟶ V) :
    (baseChangeOver L M).map ((baseChangeOver K L).map f) ≫ (towerIso L M V).hom =
      (towerIso L M W).hom ≫ (baseChangeOver K M).map f := by
  ext1
  apply bc_ext (L := M)
  · simp only [Over.comp_left, Category.assoc, towerIso_hom_fst, bcFst_map, bcFst_map_assoc,
      towerIso_hom_fst_assoc]
  · simp only [Over.comp_left, Category.assoc, towerIso_hom_hom]
    rw [Over.w, Over.w]
    exact (towerIso_hom_hom W).symm

/-- The projection along `i : M → M'` over `L`, read on `(W_L)_M ≅ W_M`. -/
@[reassoc]
theorem baseChangeProj_towerIso {M' : Type} [Field M'] [Algebra L M'] [Algebra K M']
    [IsScalarTower K L M'] (W : Over (Spec (.of K))) (i : M →ₐ[L] M') :
    SmoothProjCurve.baseChangeProj ((baseChangeOver K L).obj W) i ≫
        (towerIso L M W).hom.left =
      (towerIso L M' W).hom.left ≫ SmoothProjCurve.baseChangeProj W (i.restrictScalars K) := by
  apply bc_ext (L := M)
  · rw [Category.assoc, towerIso_hom_fst, baseChangeProj_bcFst_assoc, Category.assoc,
      baseChangeProj_bcFst, towerIso_hom_fst]
  · rw [Category.assoc, towerIso_hom_hom, baseChangeProj_hom, Category.assoc, baseChangeProj_hom,
      towerIso_hom_hom_assoc]
    rfl

variable (L M) in
/-- The isomorphism `(A_L)_M ≅ A_M` of schemes over `M`, for an abelian variety `A`. -/
def avTowerOver (A : AbelianVariety K) :
    ((A.baseChange L).baseChange M).toOver ≅ (A.baseChange M).toOver :=
  towerIso L M A.toOver

/-- `avTowerOver` lies over `A`. -/
@[reassoc]
theorem avTowerOver_hom_fst (A : AbelianVariety K) :
    (avTowerOver L M A).hom.left ≫ SmoothProjCurve.baseChangeFst A M =
      SmoothProjCurve.baseChangeFst (A.baseChange L) M ≫ SmoothProjCurve.baseChangeFst A L :=
  towerIso_hom_fst A.toOver

/-- `avTowerOver` lies over `Spec M`. -/
@[reassoc]
theorem avTowerOver_hom_hom (A : AbelianVariety K) :
    (avTowerOver L M A).hom.left ≫ (A.baseChange M).toOver.hom =
      ((A.baseChange L).baseChange M).toOver.hom :=
  Over.w (avTowerOver L M A).hom

/-- The inverse of `avTowerOver` lies over `A`. -/
@[reassoc]
theorem avTowerOver_inv_fst (A : AbelianVariety K) :
    (avTowerOver L M A).inv.left ≫ SmoothProjCurve.baseChangeFst (A.baseChange L) M ≫
      SmoothProjCurve.baseChangeFst A L = SmoothProjCurve.baseChangeFst A M := by
  rw [← avTowerOver_hom_fst, ← Category.assoc, ← Over.comp_left, Iso.inv_hom_id, Over.id_left,
    Category.id_comp]

variable (L M) in
/-- `avTowerOver` preserves the identity. -/
theorem unit_avTowerOver (A : AbelianVariety K) :
    η[((A.baseChange L).baseChange M).toOver] ≫ (avTowerOver L M A).hom =
      η[(A.baseChange M).toOver] := by
  ext1
  rw [Over.comp_left]
  apply av_ext (L := M)
  · rw [Category.assoc, avTowerOver_hom_fst, ← Category.assoc, unit_left_fst, Category.assoc,
      unit_left_fst, unit_left_fst, spec_tower_assoc]
  · rw [Category.assoc, avTowerOver_hom_hom]
    exact (Over.w η[((A.baseChange L).baseChange M).toOver]).trans
      (Over.w η[(A.baseChange M).toOver]).symm

variable (L M) in
/-- The isomorphism `(A_L)_M ≅ A_M` of abelian varieties over `M`. -/
def avTowerIso (A : AbelianVariety K) : (A.baseChange L).baseChange M ≅ A.baseChange M where
  hom := (Hom.equivPointed _ _).symm ⟨(avTowerOver L M A).hom, unit_avTowerOver L M A⟩
  inv := (Hom.equivPointed _ _).symm ⟨(avTowerOver L M A).inv, by
    rw [Iso.comp_inv_eq]
    exact (unit_avTowerOver L M A).symm⟩
  hom_inv_id := Hom.toOverHom_injective (by
    rw [Hom.toOverHom_comp, Hom.toOverHom_equivPointed_symm_apply,
      Hom.toOverHom_equivPointed_symm_apply, Iso.hom_inv_id, Hom.toOverHom_id])
  inv_hom_id := Hom.toOverHom_injective (by
    rw [Hom.toOverHom_comp, Hom.toOverHom_equivPointed_symm_apply,
      Hom.toOverHom_equivPointed_symm_apply, Iso.inv_hom_id, Hom.toOverHom_id])

/-- The underlying morphism of `avTowerIso` is `avTowerOver`. -/
@[simp]
theorem toOverHom_avTowerIso_hom (A : AbelianVariety K) :
    Hom.toOverHom (avTowerIso L M A).hom = (avTowerOver L M A).hom :=
  Hom.toOverHom_equivPointed_symm_apply _

/-- The underlying morphism of the inverse of `avTowerIso`. -/
@[simp]
theorem toOverHom_avTowerIso_inv (A : AbelianVariety K) :
    Hom.toOverHom (avTowerIso L M A).inv = (avTowerOver L M A).inv :=
  Hom.toOverHom_equivPointed_symm_apply _

end Tower

/-! ### The Albanese property along an isomorphism of the source -/

/-- The Albanese property is transported along an isomorphism of pointed sources. -/
theorem isAlbanese_iso_comp {k : Type} [Field k] {X X' : Over (Spec (.of k))}
    {x₀ : 𝟙_ (Over (Spec (.of k))) ⟶ X} {x₀' : 𝟙_ (Over (Spec (.of k))) ⟶ X'} (e : X' ≅ X)
    (he : x₀' ≫ e.hom = x₀) {J : AbelianVariety k} {a : X ⟶ J.toOver}
    (h : AbelianVariety.IsAlbanese x₀ a) : AbelianVariety.IsAlbanese x₀' (e.hom ≫ a) where
  comp_eq_one := by rw [← Category.assoc, he, h.comp_eq_one]
  existsUnique_fac A f hf := by
    obtain ⟨φ, hφ, hu⟩ := h.existsUnique_fac A (e.inv ≫ f)
      (by rw [← he, Category.assoc, e.hom_inv_id_assoc, hf])
    refine ⟨φ, ?_, fun ψ hψ ↦ hu ψ ?_⟩
    · change (e.hom ≫ a) ≫ _ = f
      rw [Category.assoc, hφ, e.hom_inv_id_assoc]
    · change (e.hom ≫ a) ≫ _ = f at hψ
      rw [← hψ, Category.assoc, e.inv_hom_id_assoc]

namespace SmoothProjCurve

variable {K : Type} [Field K]

/-! ### The curve `X_L` -/

/-- **The base change `X_L` of a curve**, as a curve over `L`. -/
abbrev baseChangeCurve (X : SmoothProjCurve K) (L : Type) [Field L] [Algebra K L] :
    SmoothProjCurve L where
  toOver := X.baseChange L
  smooth := inferInstanceAs
    (Smooth (pullback.snd X.toOver.hom (Spec.map (CommRingCat.ofHom (algebraMap K L)))))
  proper := inferInstanceAs
    (IsProper (pullback.snd X.toOver.hom (Spec.map (CommRingCat.ofHom (algebraMap K L)))))
  geometricallyIntegral := inferInstanceAs
    (GeometricallyIntegral
      (pullback.snd X.toOver.hom (Spec.map (CommRingCat.ofHom (algebraMap K L)))))
  dim_eq_one :=
    (TauCeti.AlgebraicGeometry.topologicalKrullDim_pullback_Spec_map_of_field X.toOver.hom).trans
      X.dim_eq_one

section Tower

variable {L M M' : Type} [Field L] [Algebra K L] [Field M] [Algebra L M] [Algebra K M]
  [IsScalarTower K L M] [Field M'] [Algebra L M'] [Algebra K M'] [IsScalarTower K L M']

variable (L M) in
/-- The isomorphism `(X_L)_M ≅ X_M` over `M`. -/
def curveTowerIso (X : SmoothProjCurve K) :
    (X.baseChangeCurve L).baseChange M ≅ X.baseChange M :=
  towerIso L M X.toOver

omit [Field M'] [Algebra L M'] [Algebra K M'] [IsScalarTower K L M'] in
/-- `curveTowerIso` is natural in the curve. -/
@[reassoc]
theorem curveTowerIso_naturality {X Y : SmoothProjCurve K} (π : Y.toOver ⟶ X.toOver) :
    baseChangeMap (X := X.baseChangeCurve L) (Y := Y.baseChangeCurve L) (baseChangeMap π L) M ≫
        (curveTowerIso L M X).hom = (curveTowerIso L M Y).hom ≫ baseChangeMap π M :=
  towerIso_hom_naturality π

/-- The projection along `i : M → M'` over `L`, read on `(X_L)_M ≅ X_M`. -/
@[reassoc]
theorem baseChangeProj_curveTowerIso (X : SmoothProjCurve K) (i : M →ₐ[L] M') :
    baseChangeProj (X.baseChangeCurve L).toOver i ≫ (curveTowerIso L M X).hom.left =
      (curveTowerIso L M' X).hom.left ≫ baseChangeProj X.toOver (i.restrictScalars K) :=
  baseChangeProj_towerIso X.toOver i

end Tower

/-! ### The Abel–Jacobi system of `X_L` -/

namespace AbelJacobiSystem

variable {X Y : SmoothProjCurve K} (𝒥 : X.AbelJacobiSystem) (L : Type) [Field L] [Algebra K L]

/-- The Abel–Jacobi map of `X_L` over `M/L` at `y`: the map of `𝒥` over `M` at the image of `y`
in `X_M`, transported along `(X_L)_M ≅ X_M` and `(J_L)_M ≅ J_M`. -/
def baseChangeAbelJacobi (M : Type) [Field M] [Algebra L M] [Algebra K M] [IsScalarTower K L M]
    (y : (X.baseChangeCurve L).Point M) :
    (X.baseChangeCurve L).baseChange M ⟶ ((𝒥.J.baseChange L).baseChange M).toOver :=
  (curveTowerIso L M X).hom ≫ 𝒥.abelJacobi M (y ≫ (curveTowerIso L M X).hom) ≫
    Hom.toOverHom (avTowerIso L M 𝒥.J).inv

section Properties

variable (M : Type) [Field M] [Algebra L M] [Algebra K M] [IsScalarTower K L M]

/-- The Abel–Jacobi maps of the base change have the Albanese property. -/
theorem isAlbanese_baseChangeAbelJacobi (y : (X.baseChangeCurve L).Point M) :
    AbelianVariety.IsAlbanese y (𝒥.baseChangeAbelJacobi L M y) :=
  isAlbanese_iso_comp (curveTowerIso L M X) rfl
    ((𝒥.isAlbanese M _).of_iso (avTowerIso L M 𝒥.J).symm)

/-- The Abel–Jacobi maps of the base change translate under a change of base point. -/
theorem baseChangeAbelJacobi_translate (y₀ y₁ : (X.baseChangeCurve L).Point M) :
    𝒥.baseChangeAbelJacobi L M y₁ = 𝒥.baseChangeAbelJacobi L M y₀ /
      (toUnit _ ≫ y₁ ≫ 𝒥.baseChangeAbelJacobi L M y₀) := by
  simp only [baseChangeAbelJacobi]
  rw [𝒥.abelJacobi_translate M (y₀ ≫ (curveTowerIso L M X).hom)
    (y₁ ≫ (curveTowerIso L M X).hom), GrpObj.div_comp, GrpObj.comp_div]
  simp only [Category.assoc, comp_toUnit_assoc]

/-- The Abel–Jacobi maps of the base change commute with extension of the field over `L`. -/
theorem baseChangeAbelJacobi_baseChange {M' : Type} [Field M'] [Algebra L M'] [Algebra K M']
    [IsScalarTower K L M'] (i : M →ₐ[L] M') (y : (X.baseChangeCurve L).Point M)
    (y' : (X.baseChangeCurve L).Point M')
    (hy : y'.left ≫ baseChangeProj (X.baseChangeCurve L).toOver i =
      Spec.map (CommRingCat.ofHom i.toRingHom) ≫ y.left) :
    baseChangeProj (X.baseChangeCurve L).toOver i ≫ (𝒥.baseChangeAbelJacobi L M y).left ≫
        baseChangeFst (𝒥.J.baseChange L) M =
      (𝒥.baseChangeAbelJacobi L M' y').left ≫ baseChangeFst (𝒥.J.baseChange L) M' := by
  have hy' : (y' ≫ (curveTowerIso L M' X).hom).left ≫ baseChangeProj X.toOver
      (i.restrictScalars K) = Spec.map (CommRingCat.ofHom (i.restrictScalars K).toRingHom) ≫
        (y ≫ (curveTowerIso L M X).hom).left := by
    rw [Over.comp_left, Over.comp_left, Category.assoc, ← baseChangeProj_curveTowerIso,
      ← Category.assoc, hy, Category.assoc]
    rfl
  have hK := 𝒥.abelJacobi_baseChange M M' (i.restrictScalars K) _ _ hy'
  apply av_ext (L := L)
  · simp only [baseChangeAbelJacobi, Over.comp_left, toOverHom_avTowerIso_inv, Category.assoc,
      avTowerOver_inv_fst]
    rw [baseChangeProj_curveTowerIso_assoc, hK]
  · simp only [Category.assoc]
    rw [left_baseChangeFst_hom, left_baseChangeFst_hom, baseChangeProj_hom_assoc,
      spec_algHom_comp]

end Properties

/-- **The base change of an Abel–Jacobi system** to a field `L/K`: an `AbelJacobiSystem` on
`X_L` whose Jacobian is `J_L` (`baseChange_J`). Over `M/L`, its Abel–Jacobi map at `y` is that of
`𝒥` over `M` at the image of `y` in `X_M` (`baseChange_abelJacobi`). -/
def baseChange : (X.baseChangeCurve L).AbelJacobiSystem where
  J := 𝒥.J.baseChange L
  abelJacobi M _ _ y :=
    letI : Algebra K M := Algebra.compHom M (algebraMap K L)
    haveI : IsScalarTower K L M := IsScalarTower.of_algebraMap_eq' rfl
    𝒥.baseChangeAbelJacobi L M y
  isAlbanese M _ _ y :=
    letI : Algebra K M := Algebra.compHom M (algebraMap K L)
    haveI : IsScalarTower K L M := IsScalarTower.of_algebraMap_eq' rfl
    𝒥.isAlbanese_baseChangeAbelJacobi L M y
  abelJacobi_translate M _ _ y₀ y₁ :=
    letI : Algebra K M := Algebra.compHom M (algebraMap K L)
    haveI : IsScalarTower K L M := IsScalarTower.of_algebraMap_eq' rfl
    𝒥.baseChangeAbelJacobi_translate L M y₀ y₁
  abelJacobi_baseChange M M' _ _ _ _ i y y' hy :=
    letI : Algebra K M := Algebra.compHom M (algebraMap K L)
    haveI : IsScalarTower K L M := IsScalarTower.of_algebraMap_eq' rfl
    letI : Algebra K M' := Algebra.compHom M' (algebraMap K L)
    haveI : IsScalarTower K L M' := IsScalarTower.of_algebraMap_eq' rfl
    𝒥.baseChangeAbelJacobi_baseChange L M i y y' hy

/-- The Jacobian of the base change is the base change of the Jacobian. -/
@[simp]
theorem baseChange_J : (𝒥.baseChange L).J = 𝒥.J.baseChange L :=
  rfl

/-- The Abel–Jacobi maps of the base change, for any `K`-algebra structure on `M` through `L`. -/
theorem baseChange_abelJacobi (M : Type) [Field M] [Algebra L M] [Algebra K M]
    [IsScalarTower K L M] (y : (X.baseChangeCurve L).Point M) :
    (𝒥.baseChange L).abelJacobi M y = 𝒥.baseChangeAbelJacobi L M y := by
  have h : ‹Algebra K M› = Algebra.compHom M (algebraMap K L) :=
    Algebra.algebra_ext _ _ fun r ↦ IsScalarTower.algebraMap_apply K L M r
  subst h
  rfl

/-! ### Pushforward commutes with base change -/

variable (𝒥Y : Y.AbelJacobiSystem) (𝒥X : X.AbelJacobiSystem)

/-- **`π_*` commutes with base change.** For `π : Y → X` over `K` and a field `L/K`, the
pushforward `(π_L)_* : (J_Y)_L → (J_X)_L` of the base-changed systems is the base change of
`π_* : J_Y → J_X`. -/
theorem pushforward_baseChange [PerfectField K] [PerfectField L] (π : Y.toOver ⟶ X.toOver) :
    (𝒥Y.baseChange L).pushforward (𝒥X.baseChange L) (baseChangeMap π L) =
      Hom.baseChange (𝒥Y.pushforward 𝒥X π) L := by
  obtain ⟨M, _, _, _, _, ⟨y₀⟩⟩ := exists_galois_point (Y.baseChangeCurve L)
  let _ : Algebra K M := Algebra.compHom M (algebraMap K L)
  have : IsScalarTower K L M := IsScalarTower.of_algebraMap_eq' rfl
  apply AbelianVariety.baseChange_injective (L := M)
  rw [baseChange_pushforward (𝒥Y.baseChange L) (𝒥X.baseChange L) _ M y₀, eq_comm]
  let g := 𝒥Y.pushforward 𝒥X π
  let πL := baseChangeMap (X := X.baseChangeCurve L) (Y := Y.baseChangeCurve L)
    (baseChangeMap π L) M
  refine (baseChange_eq_pushforwardAt_iff (𝒥Y.baseChange L) (𝒥X.baseChange L)
    (baseChangeMap π L) (Hom.baseChange g L) M y₀).mpr ?_
  change (𝒥Y.baseChangeAbelJacobi L M y₀).left ≫ baseChangeFst (𝒥Y.J.baseChange L) M ≫
      (Hom.toOverHom (Hom.baseChange g L)).left =
    πL.left ≫ (𝒥X.baseChangeAbelJacobi L M (y₀ ≫ πL)).left ≫ baseChangeFst (𝒥X.J.baseChange L) M
  have hK := (baseChange_eq_pushforwardAt_iff 𝒥Y 𝒥X π _ M _).mp
    (baseChange_pushforward 𝒥Y 𝒥X π M (y₀ ≫ (curveTowerIso L M Y).hom))
  unfold PushCond at hK
  simp only [Category.assoc] at hK
  have hl : (curveTowerIso L M Y).hom.left ≫ (baseChangeMap π M).left =
      πL.left ≫ (curveTowerIso L M X).hom.left := by
    rw [← Over.comp_left, ← Over.comp_left, curveTowerIso_naturality]
  apply av_ext (L := L)
  · simp only [baseChangeAbelJacobi, Over.comp_left, Category.assoc, toOverHom_baseChange_fst,
      toOverHom_avTowerIso_inv, avTowerOver_inv_fst_assoc, avTowerOver_inv_fst]
    rw [hK, reassoc_of% hl, ← curveTowerIso_naturality]
  · simp only [Category.assoc]
    rw [Over.w (Hom.toOverHom (Hom.baseChange g L)), left_baseChangeFst_hom,
      left_baseChangeFst_hom, Over.w_assoc]

end AbelJacobiSystem

end SmoothProjCurve

end SectionConjecture
