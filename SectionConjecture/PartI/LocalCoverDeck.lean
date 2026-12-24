import SectionConjecture.PartI.LocalCovers
import SectionConjecture.AbelianVarieties.GoodReduction
import SectionConjecture.Standard.AlbaneseModel
import SectionConjecture.Foundations.AbVarBridge
import TauCeti.AlgebraicGeometry.AbelianVariety.MorphismGroup

/-!
# The deck transformations of the covers `X ×_{A,[N]} A`

Draft §5, splitglobal.tex l.11–12: over `K̄` the cover `C_n → X` is the pullback of `[p^n]` by
the Abel map, and its deck group is `J_X[p^n]`, acting by translation on the second factor. Here,
for the covers `LocalCover.cover 𝒥 z N = X_k ×_{A,[N]} A` of `LocalCovers.lean`:

* `LocalCover.translate`: the automorphism `(x, u) ↦ (x, u · t)` for an `N`-torsion point
  `t ∈ A(k)` (the group law of `A` is written multiplicatively);
* `LocalCover.deck`: the homomorphism `A(k)[N] → Aut (C_N)` it gives, for points of `J` over `k`
  viewed over `K` (`SAV.AbVar.Point`), as in `CoverTower`.

Morphisms into a base change `Y_k` correspond to morphisms over `K` into `Y` (the adjunction
`Over.map ⊣ Over.pullback`), and for a group object this correspondence is a group isomorphism
(`adjunction_homEquiv_symm_mul`); `LocalCover.homEquivMul` records it.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj TauCeti.AlgebraicGeometry.AbelianVariety.Hom

namespace SectionConjecture.LocalCover

variable {K : Type} [Field K] {k : Type} [Field k] [Algebra K k]

local notation "sk" => Spec.map (CommRingCat.ofHom (algebraMap K k))

/-- Morphisms into the base change of a group object `G` correspond to morphisms over `K`
into `G`, as groups. -/
def homEquivMul (Y : Over (Spec (.of k))) (G : Over (Spec (.of K))) [GrpObj G] :
    (Y ⟶ (Over.pullback sk).obj G) ≃* ((Over.map sk).obj Y ⟶ G) :=
  { ((Over.mapPullbackAdj sk).homEquiv Y G).symm with
    map_mul' := adjunction_homEquiv_symm_mul (Over.mapPullbackAdj sk) Y G }

theorem homEquivMul_apply {Y : Over (Spec (.of k))} {G : Over (Spec (.of K))} [GrpObj G]
    (a : Y ⟶ (Over.pullback sk).obj G) :
    homEquivMul Y G a = ((Over.mapPullbackAdj sk).homEquiv Y G).symm a :=
  rfl

/-- `Spec k`, the unit over `k`, viewed over `K`, is `SAV.spec K k`. -/
def unitSpec : (Over.map sk).obj (𝟙_ (Over (Spec (.of k)))) ⟶ SAV.spec K k :=
  Over.homMk (𝟙 _) (by simp)

/-- A point over `k` of a scheme `G` over `K`, as a `k`-point of the base change `G_k`. -/
def pointOfSpec {G : Over (Spec (.of K))} (s : SAV.spec K k ⟶ G) :
    𝟙_ (Over (Spec (.of k))) ⟶ (Over.pullback sk).obj G :=
  (Over.mapPullbackAdj sk).homEquiv _ _ (unitSpec ≫ s)

theorem homEquiv_symm_pointOfSpec {G : Over (Spec (.of K))} (s : SAV.spec K k ⟶ G) :
    ((Over.mapPullbackAdj sk).homEquiv _ _).symm (pointOfSpec s) = unitSpec ≫ s :=
  Equiv.symm_apply_apply _ _

/-- For a group object `G`, `pointOfSpec` is a homomorphism. -/
theorem pointOfSpec_mul {G : Over (Spec (.of K))} [GrpObj G] (s t : SAV.spec K k ⟶ G) :
    pointOfSpec (s * t) = pointOfSpec s * pointOfSpec t := by
  apply (homEquivMul _ G).injective
  rw [_root_.map_mul]
  simp only [homEquivMul_apply, homEquiv_symm_pointOfSpec, MonObj.comp_mul]

theorem pointOfSpec_pow {G : Over (Spec (.of K))} [GrpObj G] (s : SAV.spec K k ⟶ G) (N : ℕ) :
    pointOfSpec (s ^ N) = pointOfSpec s ^ N := by
  apply (homEquivMul _ G).injective
  rw [_root_.map_pow]
  simp only [homEquivMul_apply, homEquiv_symm_pointOfSpec, MonObj.comp_pow]

theorem pointOfSpec_one {G : Over (Spec (.of K))} [GrpObj G] :
    pointOfSpec (1 : SAV.spec K k ⟶ G) = 1 := by
  apply (homEquivMul _ G).injective
  rw [_root_.map_one]
  simp only [homEquivMul_apply, homEquiv_symm_pointOfSpec, MonObj.comp_one]

/-- A smooth projective curve over `K` has a point over the algebraic closure. -/
theorem nonempty_point_algebraicClosure (X : SmoothProjCurve K) :
    Nonempty (X.Point (AlgebraicClosure K)) := by
  obtain ⟨K', _, _, hfin, ⟨y⟩⟩ := JacobianExistence.exists_finite_point X
  have : Algebra.IsAlgebraic K K' := Algebra.IsAlgebraic.of_finite K K'
  exact ⟨pointOfSpec (SAV.specMap (IsAlgClosed.lift (M := AlgebraicClosure K)) ≫ y)⟩

variable {X : SmoothProjCurve K} (𝒥 : X.AbelJacobiSystem) (z : X.Point k)

theorem toOverHom_pow {A : AbelianVariety k} (g : A ⟶ A) (N : ℕ) :
    AbelianVariety.Hom.toOverHom (g ^ N) = AbelianVariety.Hom.toOverHom g ^ N := by
  induction N with
  | zero => simp
  | succ N ih => rw [pow_succ, AbelianVariety.Hom.toOverHom_mul, ih, pow_succ]

variable (k) in
/-- Composing with `[N]` is the `N`-th power. -/
theorem comp_mulMap {Y : Over (Spec (.of k))} (a : Y ⟶ (jac 𝒥 k).toOver) (N : ℕ) :
    a ≫ mulMap 𝒥 k N = a ^ N := by
  rw [mulMap, AbelianVariety.mulBy_eq_zpow, zpow_natCast, toOverHom_pow,
    AbelianVariety.Hom.toOverHom_id, MonObj.comp_pow, Category.comp_id]

/-- **The translation `(x, u) ↦ (x, u · t)`** of `C_N = X_k ×_{A,[N]} A` by an `N`-torsion point
`t ∈ A(k)` (draft §5, splitglobal.tex l.11–12). -/
def translate {N : ℕ} (t : 𝟙_ (Over (Spec (.of k))) ⟶ (jac 𝒥 k).toOver) (ht : t ^ N = 1) :
    cover 𝒥 z N ⟶ cover 𝒥 z N :=
  pullback.lift (toCurve 𝒥 z N) (toJac 𝒥 z N * (toUnit _ ≫ t)) (by
    rw [toCurve_abelEmbedding, comp_mulMap, comp_mulMap, mul_pow, ← MonObj.comp_pow, ht,
      MonObj.comp_one, mul_one])

@[reassoc (attr := simp)]
theorem translate_toCurve {N : ℕ} (t : 𝟙_ (Over (Spec (.of k))) ⟶ (jac 𝒥 k).toOver)
    (ht : t ^ N = 1) : translate 𝒥 z t ht ≫ toCurve 𝒥 z N = toCurve 𝒥 z N :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem translate_toJac {N : ℕ} (t : 𝟙_ (Over (Spec (.of k))) ⟶ (jac 𝒥 k).toOver)
    (ht : t ^ N = 1) :
    translate 𝒥 z t ht ≫ toJac 𝒥 z N = toJac 𝒥 z N * (toUnit _ ≫ t) :=
  pullback.lift_snd _ _ _

theorem translate_one {N : ℕ} (ht : (1 : 𝟙_ (Over (Spec (.of k))) ⟶ (jac 𝒥 k).toOver) ^ N = 1) :
    translate 𝒥 z 1 ht = 𝟙 _ := by
  refine hom_ext 𝒥 z ?_ ?_
  · simp
  · simp [MonObj.comp_one]

theorem translate_mul {N : ℕ} (s t : 𝟙_ (Over (Spec (.of k))) ⟶ (jac 𝒥 k).toOver)
    (hs : s ^ N = 1) (ht : t ^ N = 1) (hst : (s * t) ^ N = 1) :
    translate 𝒥 z (s * t) hst = translate 𝒥 z s hs ≫ translate 𝒥 z t ht := by
  refine hom_ext 𝒥 z ?_ ?_
  · simp
  · have h : translate 𝒥 z s hs ≫ toUnit _ ≫ t = toUnit _ ≫ t := by
      rw [← Category.assoc, comp_toUnit]
    rw [translate_toJac, Category.assoc, translate_toJac, MonObj.comp_mul (translate 𝒥 z s hs),
      translate_toJac, h, MonObj.comp_mul (toUnit _), mul_assoc]

/-- A point of `J` over `k`, as a morphism over `K`. -/
def ptHom (t : (ofTC 𝒥.J).Point k) : SAV.spec K k ⟶ 𝒥.J.toOver :=
  Additive.toMul t

theorem ptHom_add (s t : (ofTC 𝒥.J).Point k) : ptHom 𝒥 (s + t) = ptHom 𝒥 s * ptHom 𝒥 t :=
  rfl

theorem ptHom_zero : ptHom 𝒥 (0 : (ofTC 𝒥.J).Point k) = 1 :=
  rfl

/-- The `k`-points of `A = J_k` given by the points of `J` over `k`, as a homomorphism. -/
def jacPointHom :
    Multiplicative ((ofTC 𝒥.J).Point k) →* (𝟙_ (Over (Spec (.of k))) ⟶ (jac 𝒥 k).toOver) where
  toFun t := pointOfSpec (ptHom 𝒥 t.toAdd)
  map_one' := by
    change pointOfSpec (ptHom 𝒥 0) = 1
    rw [ptHom_zero]
    exact pointOfSpec_one
  map_mul' s t := by
    change pointOfSpec (ptHom 𝒥 (s.toAdd + t.toAdd)) = _
    rw [ptHom_add]
    exact pointOfSpec_mul _ _

/-- The `k`-point of `A = J_k` given by a point of `J` over `k`. -/
abbrev jacPoint (t : (ofTC 𝒥.J).Point k) : 𝟙_ (Over (Spec (.of k))) ⟶ (jac 𝒥 k).toOver :=
  jacPointHom 𝒥 (Multiplicative.ofAdd t)

theorem homEquiv_symm_jacPoint (t : (ofTC 𝒥.J).Point k) :
    ((Over.mapPullbackAdj sk).homEquiv _ _).symm (jacPoint 𝒥 t) =
      unitSpec ≫ (Additive.toMul t : SAV.spec K k ⟶ 𝒥.J.toOver) :=
  homEquiv_symm_pointOfSpec _

theorem jacPoint_add (s t : (ofTC 𝒥.J).Point k) :
    jacPoint 𝒥 (s + t) = jacPoint 𝒥 s * jacPoint 𝒥 t := by
  rw [jacPoint, jacPoint, jacPoint, ofAdd_add, _root_.map_mul]

theorem jacPoint_neg (t : (ofTC 𝒥.J).Point k) : jacPoint 𝒥 (-t) = (jacPoint 𝒥 t)⁻¹ := by
  rw [jacPoint, jacPoint, ofAdd_neg, _root_.map_inv]

theorem jacPoint_zero : jacPoint 𝒥 (0 : (ofTC 𝒥.J).Point k) = 1 := by
  rw [jacPoint, ofAdd_zero, _root_.map_one]

theorem jacPoint_nsmul (t : (ofTC 𝒥.J).Point k) (N : ℕ) :
    jacPoint 𝒥 (N • t) = jacPoint 𝒥 t ^ N := by
  rw [jacPoint, jacPoint, ofAdd_nsmul, _root_.map_pow]

theorem jacPoint_pow_eq_one {N : ℕ} (t : AddSubgroup.torsionBy ((ofTC 𝒥.J).Point k) (N : ℤ)) :
    jacPoint 𝒥 (t : (ofTC 𝒥.J).Point k) ^ N = 1 := by
  rw [← jacPoint_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp t.2, jacPoint_zero]

/-- A morphism into `A = J_k` over `k`, as a morphism into `J` over `K`. -/
def toJacOver {Y : Over (Spec (.of k))} (a : Y ⟶ (jac 𝒥 k).toOver) :
    (Over.map sk).obj Y ⟶ 𝒥.J.toOver :=
  ((Over.mapPullbackAdj sk).homEquiv _ _).symm a

theorem toJacOver_eq {Y : Over (Spec (.of k))} (a : Y ⟶ (jac 𝒥 k).toOver) :
    toJacOver 𝒥 a = (Over.map sk).map a ≫ (Over.mapPullbackAdj sk).counit.app 𝒥.J.toOver :=
  Adjunction.homEquiv_counit _ _ _ _

theorem toJacOver_mul {Y : Over (Spec (.of k))} (a b : Y ⟶ (jac 𝒥 k).toOver) :
    toJacOver 𝒥 (a * b) = toJacOver 𝒥 a * toJacOver 𝒥 b :=
  _root_.map_mul (homEquivMul Y 𝒥.J.toOver) a b

theorem toJacOver_pow {Y : Over (Spec (.of k))} (a : Y ⟶ (jac 𝒥 k).toOver) (N : ℕ) :
    toJacOver 𝒥 (a ^ N) = toJacOver 𝒥 a ^ N :=
  _root_.map_pow (homEquivMul Y 𝒥.J.toOver) a N

theorem toJacOver_comp {Y Y' : Over (Spec (.of k))} (g : Y' ⟶ Y) (a : Y ⟶ (jac 𝒥 k).toOver) :
    toJacOver 𝒥 (g ≫ a) = (Over.map sk).map g ≫ toJacOver 𝒥 a :=
  Adjunction.homEquiv_naturality_left_symm _ _ _

theorem toJacOver_jacPoint {Y : Over (Spec (.of k))} (t : (ofTC 𝒥.J).Point k) :
    toJacOver 𝒥 (toUnit Y ≫ jacPoint 𝒥 t) =
      (Over.map sk).map (toUnit Y) ≫ unitSpec ≫ (Additive.toMul t : SAV.spec K k ⟶ 𝒥.J.toOver) := by
  rw [toJacOver_comp, toJacOver, homEquiv_symm_jacPoint]

/-- **The deck group `A[N]` of `C_N`** (draft §5, splitglobal.tex l.11–12): an `N`-torsion point
`t` of `J` over `k` acts on `C_N` by the translation `(x, u) ↦ (x, u · t)`. -/
def deck (N : ℕ) :
    Multiplicative (AddSubgroup.torsionBy ((ofTC 𝒥.J).Point k) (N : ℤ)) →* Aut (cover 𝒥 z N) where
  toFun t :=
    { hom := translate 𝒥 z _ (jacPoint_pow_eq_one 𝒥 t.toAdd)
      inv := translate 𝒥 z _ (jacPoint_pow_eq_one 𝒥 (-t.toAdd))
      hom_inv_id := by
        have h : jacPoint 𝒥 ((t.toAdd : (ofTC 𝒥.J).Point k)) *
            jacPoint 𝒥 ((-t.toAdd : AddSubgroup.torsionBy _ _) : (ofTC 𝒥.J).Point k) = 1 := by
          rw [AddSubgroup.coe_neg, jacPoint_neg, mul_inv_cancel]
        rw [← translate_mul (hst := by rw [h, one_pow]), ← translate_one 𝒥 z (one_pow N)]
        congr 1
      inv_hom_id := by
        have h : jacPoint 𝒥 ((-t.toAdd : AddSubgroup.torsionBy _ _) : (ofTC 𝒥.J).Point k) *
            jacPoint 𝒥 ((t.toAdd : (ofTC 𝒥.J).Point k)) = 1 := by
          rw [AddSubgroup.coe_neg, jacPoint_neg, inv_mul_cancel]
        rw [← translate_mul (hst := by rw [h, one_pow]), ← translate_one 𝒥 z (one_pow N)]
        congr 1 }
  map_one' := by
    ext1
    change translate 𝒥 z _ (jacPoint_pow_eq_one 𝒥 (Multiplicative.toAdd 1)) = 𝟙 _
    rw [← translate_one 𝒥 z (one_pow N)]
    congr 1
    exact jacPoint_zero 𝒥
  map_mul' s t := by
    ext1
    change translate 𝒥 z _ (jacPoint_pow_eq_one 𝒥 (s * t).toAdd) =
      translate 𝒥 z _ (jacPoint_pow_eq_one 𝒥 t.toAdd) ≫
        translate 𝒥 z _ (jacPoint_pow_eq_one 𝒥 s.toAdd)
    have h : jacPoint 𝒥 (((s * t).toAdd : AddSubgroup.torsionBy _ _) : (ofTC 𝒥.J).Point k) =
        jacPoint 𝒥 ((t.toAdd : (ofTC 𝒥.J).Point k)) *
          jacPoint 𝒥 ((s.toAdd : (ofTC 𝒥.J).Point k)) := by
      rw [toAdd_mul, AddSubgroup.coe_add, jacPoint_add, mul_comm]
    rw [← translate_mul (hst := by rw [← h]; exact jacPoint_pow_eq_one 𝒥 _)]
    congr 1

@[simp]
theorem deck_hom (N : ℕ)
    (t : Multiplicative (AddSubgroup.torsionBy ((ofTC 𝒥.J).Point k) (N : ℤ))) :
    (deck 𝒥 z N t).hom = translate 𝒥 z _ (jacPoint_pow_eq_one 𝒥 t.toAdd) :=
  rfl

end SectionConjecture.LocalCover
