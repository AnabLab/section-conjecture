import SectionConjecture.PartI.LocalCoverDeck

/-!
# Translations of the local covers over an extension (#586)

Item L2 of the Theorem 5.1 work list (#557, #586), first part. The cover
`C_N = X ×_{A,[N]} A` of `LocalCovers.lean` is a torsor under `A[N]`: an `N`-torsion point `t`
acts by `(x, u) ↦ (x, u + t)` over `X`. `LocalCoverDeck.lean` has these translations on `C_N`
for torsion points over `k` (`LocalCover.translate`, `LocalCover.deck`). The torsion points are
in general defined only over an extension `Ω` of `k`, so here the translations act on the base
change `(C_N)_Ω`, which is what the quotients of §4 need.

* `translateBy c s`: for `c : Y → C_N` and `s : Y → A` with `[N] s = 0`, the map `y ↦ c(y) + s(y)`
  of schemes over `k`, with `translateBy_toCurve`, `translateBy_translateBy` and
  `comp_translateBy`;
* `pointMorph t : Spec Ω → A` over `k` for a point `t ∈ J(Ω)` (through `homEquivMul`), additive in
  `t`;
* `translateΩ 𝒥 z Ω N t ht : (C_N)_Ω ⟶ (C_N)_Ω` for `t ∈ J(Ω)` with `N t = 0`, a morphism over
  `X_Ω` (`translateΩ_toCurve`), with `translateΩ_zero`, `translateΩ_add` and `translateΩ_comm`;
* `translateΩ_map`: the maps `C_N → C_{N'}`, `(x, u) ↦ (x, d u)` for `N = N' d`, carry the
  translation by `t` to the translation by `d t`.

In §4 (splitlocal.tex l.25–75) the covers `Y_n` and `Z_n` are quotients of `C_{p^n}` by groups
of these translations, and the deck action of `L/p^b L` on `Z_n` defines the projector `E`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory TauCeti.AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj TauCeti.AlgebraicGeometry.AbelianVariety.Hom

namespace SectionConjecture.LocalCover

variable {K : Type} [Field K] {X : SmoothProjCurve K} (𝒥 : X.AbelJacobiSystem)
  {k : Type} [Field k] [Algebra K k] (z : X.Point k)

local notation "sk" => Spec.map (CommRingCat.ofHom (algebraMap K k))

/-! ### Pointwise translation -/

variable {z} in
/-- **Pointwise translation** on `C_N`: for `c : Y → C_N` and `s : Y → A` with `[N] s = 0`, the
map `y ↦ c(y) + s(y)`, that is `(x, u) ↦ (x, u + s)`. -/
def translateBy {N : ℕ} {Y : Over (Spec (.of k))} (c : Y ⟶ cover 𝒥 z N)
    (s : Y ⟶ (jac 𝒥 k).toOver) (hs : s ^ N = 1) : Y ⟶ cover 𝒥 z N :=
  pullback.lift (c ≫ toCurve 𝒥 z N) ((c ≫ toJac 𝒥 z N) * s) (by
    rw [comp_mulMap, mul_pow, hs, mul_one, ← comp_mulMap, Category.assoc, Category.assoc,
      toCurve_abelEmbedding])

variable {z}

@[reassoc (attr := simp)]
theorem translateBy_toCurve {N : ℕ} {Y : Over (Spec (.of k))} (c : Y ⟶ cover 𝒥 z N)
    (s : Y ⟶ (jac 𝒥 k).toOver) (hs : s ^ N = 1) :
    translateBy 𝒥 c s hs ≫ toCurve 𝒥 z N = c ≫ toCurve 𝒥 z N :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem translateBy_toJac {N : ℕ} {Y : Over (Spec (.of k))} (c : Y ⟶ cover 𝒥 z N)
    (s : Y ⟶ (jac 𝒥 k).toOver) (hs : s ^ N = 1) :
    translateBy 𝒥 c s hs ≫ toJac 𝒥 z N = (c ≫ toJac 𝒥 z N) * s :=
  pullback.lift_snd _ _ _

theorem translateBy_one {N : ℕ} {Y : Over (Spec (.of k))} (c : Y ⟶ cover 𝒥 z N) :
    translateBy 𝒥 c 1 (one_pow N) = c := by
  refine hom_ext 𝒥 z ?_ ?_
  · rw [translateBy_toCurve]
  · rw [translateBy_toJac, mul_one]

theorem translateBy_translateBy {N : ℕ} {Y : Over (Spec (.of k))} (c : Y ⟶ cover 𝒥 z N)
    (s s' : Y ⟶ (jac 𝒥 k).toOver) (hs : s ^ N = 1) (hs' : s' ^ N = 1) :
    translateBy 𝒥 (translateBy 𝒥 c s hs) s' hs' =
      translateBy 𝒥 c (s * s') (by rw [mul_pow, hs, hs', mul_one]) := by
  refine hom_ext 𝒥 z ?_ ?_
  · rw [translateBy_toCurve, translateBy_toCurve, translateBy_toCurve]
  · rw [translateBy_toJac, translateBy_toJac, translateBy_toJac, mul_assoc]

theorem comp_translateBy {N : ℕ} {Y Y' : Over (Spec (.of k))} (g : Y' ⟶ Y)
    (c : Y ⟶ cover 𝒥 z N) (s : Y ⟶ (jac 𝒥 k).toOver) (hs : s ^ N = 1) :
    g ≫ translateBy 𝒥 c s hs =
      translateBy 𝒥 (g ≫ c) (g ≫ s) (by rw [← MonObj.comp_pow, hs, MonObj.comp_one]) := by
  refine hom_ext 𝒥 z ?_ ?_
  · rw [Category.assoc, translateBy_toCurve, translateBy_toCurve, Category.assoc]
  · rw [Category.assoc, translateBy_toJac, translateBy_toJac, MonObj.comp_mul, Category.assoc]

/-! ### Translation by a torsion point over an extension -/

variable (Ω : Type) [Field Ω] [Algebra k Ω]

local notation "sΩ" => Spec.map (CommRingCat.ofHom (algebraMap k Ω))


variable (z) in
/-- `(C_N)_Ω` as a scheme over `k`. -/
abbrev coverΩ (N : ℕ) : Over (Spec (.of k)) :=
  (Over.map sΩ).obj ((baseChangeOver k Ω).obj (cover 𝒥 z N))

/-- The projection `W_Ω → W` over `k`. -/
def projΩ (W : Over (Spec (.of k))) : (Over.map sΩ).obj ((baseChangeOver k Ω).obj W) ⟶ W :=
  Over.homMk (pullback.fst _ _) pullback.condition

variable (z) in
/-- The projection `(C_N)_Ω → C_N` over `k`. -/
abbrev fstΩ (N : ℕ) : coverΩ 𝒥 z Ω N ⟶ cover 𝒥 z N :=
  projΩ Ω (cover 𝒥 z N)

/-- The projection `W_Ω → Spec Ω` over `k`. -/
def projSpecΩ (W : Over (Spec (.of k))) : (Over.map sΩ).obj ((baseChangeOver k Ω).obj W) ⟶
    SAV.spec k Ω :=
  Over.homMk (pullback.snd _ _) rfl

variable (z) in
/-- The projection `(C_N)_Ω → Spec Ω` over `k`. -/
abbrev sndΩ (N : ℕ) : coverΩ 𝒥 z Ω N ⟶ SAV.spec k Ω :=
  projSpecΩ Ω (cover 𝒥 z N)

variable {Ω} [Algebra K Ω] [IsScalarTower K k Ω]

/-- `Spec Ω` over `k`, viewed over `K`, is `Spec Ω` over `K`. -/
def specTower : (Over.map sk).obj (SAV.spec k Ω) ⟶ SAV.spec K Ω :=
  Over.homMk (𝟙 _) (by
    change 𝟙 _ ≫ Spec.map (CommRingCat.ofHom (algebraMap K Ω)) =
      Spec.map (CommRingCat.ofHom (algebraMap k Ω)) ≫ sk
    rw [Category.id_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      ← IsScalarTower.algebraMap_eq])

variable (k) in
/-- A point `t ∈ J(Ω)`, as a morphism `Spec Ω → A = J_k` over `k`. -/
def pointMorph (t : (ofTC 𝒥.J).Point Ω) : SAV.spec k Ω ⟶ (jac 𝒥 k).toOver :=
  (homEquivMul (SAV.spec k Ω) 𝒥.J.toOver).symm (specTower ≫ ptHom 𝒥 t)

variable (k) in
theorem pointMorph_add (s t : (ofTC 𝒥.J).Point Ω) :
    pointMorph 𝒥 k (s + t) = pointMorph 𝒥 k s * pointMorph 𝒥 k t := by
  rw [pointMorph, pointMorph, pointMorph, ptHom_add, MonObj.comp_mul, _root_.map_mul]
  rfl

variable (k) in
theorem pointMorph_zero : pointMorph 𝒥 k (0 : (ofTC 𝒥.J).Point Ω) = 1 := by
  rw [pointMorph, ptHom_zero, MonObj.comp_one, _root_.map_one]
  rfl

variable (k) in
theorem pointMorph_nsmul (N : ℕ) (t : (ofTC 𝒥.J).Point Ω) :
    pointMorph 𝒥 k (N • t) = pointMorph 𝒥 k t ^ N := by
  have h : ptHom 𝒥 (N • t) = ptHom 𝒥 t ^ N := rfl
  rw [pointMorph, pointMorph, h, MonObj.comp_pow, _root_.map_pow]
  rfl

theorem pow_eq_one_of_nsmul {N : ℕ} {t : (ofTC 𝒥.J).Point Ω} (ht : N • t = 0)
    {Y : Over (Spec (.of k))} (g : Y ⟶ SAV.spec k Ω) :
    (g ≫ pointMorph 𝒥 k t) ^ N = 1 := by
  have h : (pointMorph 𝒥 k t) ^ N = 1 := by
    rw [← pointMorph_nsmul, ht, pointMorph_zero]
  rw [← MonObj.comp_pow, h, MonObj.comp_one]

variable (z) (Ω) in
/-- **Translation by an `N`-torsion point** `t ∈ A(Ω)` on `(C_N)_Ω`: `(x, u) ↦ (x, u + t)`, a
morphism over `Ω`. -/
def translateΩ (N : ℕ) (t : (ofTC 𝒥.J).Point Ω) (ht : N • t = 0) :
    (baseChangeOver k Ω).obj (cover 𝒥 z N) ⟶ (baseChangeOver k Ω).obj (cover 𝒥 z N) :=
  Over.homMk (pullback.lift
    (translateBy 𝒥 (fstΩ 𝒥 z Ω N) (sndΩ 𝒥 z Ω N ≫ pointMorph 𝒥 k t)
      (pow_eq_one_of_nsmul 𝒥 ht _)).left (pullback.snd _ _)
    (Over.w (translateBy 𝒥 (fstΩ 𝒥 z Ω N) (sndΩ 𝒥 z Ω N ≫ pointMorph 𝒥 k t)
      (pow_eq_one_of_nsmul 𝒥 ht _)))) (pullback.lift_snd _ _ _)

/-- A morphism over `Ω` into `W_Ω` is determined by its projection to `W`. -/
theorem hom_ext_projΩ {W : Over (Spec (.of k))} {Y : Over (Spec (.of Ω))}
    {f g : Y ⟶ (baseChangeOver k Ω).obj W}
    (h : (Over.map sΩ).map f ≫ projΩ Ω W = (Over.map sΩ).map g ≫ projΩ Ω W) : f = g := by
  ext1
  exact pullback.hom_ext (congrArg Over.Hom.left h) ((Over.w f).trans (Over.w g).symm)

omit [Algebra K k] in
/-- The projections `W_Ω → W` are natural. -/
@[reassoc]
theorem map_baseChange_projΩ {W V : Over (Spec (.of k))} (g : W ⟶ V) :
    (Over.map sΩ).map ((baseChangeOver k Ω).map g) ≫ projΩ Ω V = projΩ Ω W ≫ g := by
  apply Over.OverMorphism.ext
  change pullback.lift _ _ _ ≫ pullback.fst _ _ = _
  exact pullback.lift_fst _ _ _

/-- `translateΩ` on the projection to `C_N`, as a morphism over `k`. -/
@[reassoc]
theorem map_translateΩ_fstΩ {N : ℕ} (t : (ofTC 𝒥.J).Point Ω) (ht : N • t = 0) :
    (Over.map sΩ).map (translateΩ 𝒥 z Ω N t ht) ≫ fstΩ 𝒥 z Ω N =
      translateBy 𝒥 (fstΩ 𝒥 z Ω N) (sndΩ 𝒥 z Ω N ≫ pointMorph 𝒥 k t)
        (pow_eq_one_of_nsmul 𝒥 ht _) := by
  apply Over.OverMorphism.ext
  change pullback.lift _ _ _ ≫ pullback.fst (cover 𝒥 z N).hom sΩ = _
  exact pullback.lift_fst _ _ _

@[reassoc]
theorem map_translateΩ_sndΩ {N : ℕ} (t : (ofTC 𝒥.J).Point Ω) (ht : N • t = 0) :
    (Over.map sΩ).map (translateΩ 𝒥 z Ω N t ht) ≫ sndΩ 𝒥 z Ω N = sndΩ 𝒥 z Ω N := by
  apply Over.OverMorphism.ext
  change pullback.lift _ _ _ ≫ pullback.snd (cover 𝒥 z N).hom sΩ = _
  exact pullback.lift_snd _ _ _

omit [Algebra K k] in
@[reassoc]
theorem map_baseChange_projSpecΩ {W V : Over (Spec (.of k))} (g : W ⟶ V) :
    (Over.map sΩ).map ((baseChangeOver k Ω).map g) ≫ projSpecΩ Ω V = projSpecΩ Ω W := by
  apply Over.OverMorphism.ext
  change pullback.lift _ _ _ ≫ pullback.snd _ _ = _
  exact pullback.lift_snd _ _ _

/-- **Translations are morphisms over `X_Ω`.** -/
@[reassoc]
theorem translateΩ_toCurve {N : ℕ} (t : (ofTC 𝒥.J).Point Ω) (ht : N • t = 0) :
    translateΩ 𝒥 z Ω N t ht ≫ (baseChangeOver k Ω).map (toCurve 𝒥 z N) =
      (baseChangeOver k Ω).map (toCurve 𝒥 z N) := by
  apply hom_ext_projΩ
  rw [Functor.map_comp, Category.assoc, map_baseChange_projΩ, map_translateΩ_fstΩ_assoc,
    translateBy_toCurve]

/-- Translation by `0` is the identity. -/
theorem translateΩ_zero (N : ℕ) :
    translateΩ 𝒥 z Ω N 0 (smul_zero N) = 𝟙 _ := by
  apply hom_ext_projΩ
  refine hom_ext 𝒥 z ?_ ?_
  · simp only [Category.assoc, map_translateΩ_fstΩ_assoc, translateBy_toCurve]
    exact (Category.id_comp _).symm
  · simp only [Category.assoc, map_translateΩ_fstΩ_assoc, translateBy_toJac, pointMorph_zero,
      MonObj.comp_one, mul_one]
    exact (Category.id_comp _).symm

/-- Translations compose by addition. -/
theorem translateΩ_add (N : ℕ) (s t : (ofTC 𝒥.J).Point Ω) (hs : N • s = 0)
    (ht : N • t = 0) :
    translateΩ 𝒥 z Ω N s hs ≫ translateΩ 𝒥 z Ω N t ht =
      translateΩ 𝒥 z Ω N (s + t) (by rw [smul_add, hs, ht, add_zero]) := by
  apply hom_ext_projΩ
  refine hom_ext 𝒥 z ?_ ?_
  · simp only [Functor.map_comp, Category.assoc, map_translateΩ_fstΩ_assoc, translateBy_toCurve]
  · simp only [Functor.map_comp, Category.assoc, map_translateΩ_fstΩ_assoc, translateBy_toJac,
      MonObj.comp_mul, map_translateΩ_sndΩ_assoc, mul_assoc, pointMorph_add]

/-- Translations commute. -/
theorem translateΩ_comm (N : ℕ) (s t : (ofTC 𝒥.J).Point Ω) (hs : N • s = 0)
    (ht : N • t = 0) :
    translateΩ 𝒥 z Ω N s hs ≫ translateΩ 𝒥 z Ω N t ht =
      translateΩ 𝒥 z Ω N t ht ≫ translateΩ 𝒥 z Ω N s hs := by
  rw [translateΩ_add, translateΩ_add]
  congr 1
  exact add_comm s t

/-- The maps `C_N → C_{N'}` (`(x, u) ↦ (x, [d] u)`) carry translation by `t` to translation by
`d t`. -/
@[reassoc]
theorem translateΩ_map {N N' d : ℕ} (h : N = N' * d) (t : (ofTC 𝒥.J).Point Ω)
    (ht : N • t = 0) :
    translateΩ 𝒥 z Ω N t ht ≫ (baseChangeOver k Ω).map (map 𝒥 z h) =
      (baseChangeOver k Ω).map (map 𝒥 z h) ≫
        translateΩ 𝒥 z Ω N' (d • t) (by rw [smul_smul, ← h, ht]) := by
  apply hom_ext_projΩ
  refine hom_ext 𝒥 z ?_ ?_
  · simp only [Functor.map_comp, Category.assoc, map_baseChange_projΩ_assoc,
      map_translateΩ_fstΩ_assoc, translateBy_toCurve, map_toCurve]
  · simp only [Functor.map_comp, Category.assoc, map_baseChange_projΩ_assoc,
      map_translateΩ_fstΩ_assoc, translateBy_toJac, map_toJac, MonObj.comp_mul,
      map_baseChange_projSpecΩ_assoc, comp_mulMap, pointMorph_nsmul, MonObj.comp_pow]
    exact mul_pow _ _ _

end SectionConjecture.LocalCover
