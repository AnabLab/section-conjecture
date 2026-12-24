import SectionConjecture.Foundations.AbelJacobiSystem
import TauCeti.AlgebraicGeometry.AbelianVariety.End.Basic

/-!
# The local covers `C_n` of §2 (#557, item L1)

Draft §2, `intnorms.tex` l.1–17. For a curve `X` with a `k`-point `z`, let `A`
be its Jacobian and `ι : X → A` the Abel embedding based at `z`. The draft puts
`C_n = X ×_{A,[M p^n]} A`, with maps `π_{nb} : C_n → C_b`, `(x, u) ↦ (x, [p^{n-b}] u)`, and
compatible points `o_n = (z, 0)`.

Here everything is for an arbitrary `N` in place of `M p^n`:

* `LocalCover.cover 𝒥 z N`: the fibre product `X ×_{A,[N]} A` of `ι` and `[N]`, as a scheme over
  `k`, with projections `toCurve` and `toJac`;
* `LocalCover.map (h : N = N' * d)`: the map `C_N → C_{N'}`, `(x, u) ↦ (x, [d] u)`;
* `LocalCover.basePoint`: the `k`-point `(z, 0)`.

`LocalCover.level M p n` and `LocalCover.levelMap` are the draft's `C_n` and `π_{nb}`.

The Jacobian and the Abel embedding come from a coherent system of Abel–Jacobi maps
`𝒥 : X.AbelJacobiSystem` (`Foundations/AbelJacobiSystem.lean`): `A` is `𝒥.J` over `k`, and
`ι = 𝒥.abelJacobi k z`.

The curve may be defined over a smaller field: `X` is a curve over `K`, `k` is a field over `K`,
`z ∈ X(k)`, and `C_N` is a cover of `X_k`. The draft's setting is `K = k`. A curve over a number
field `K` with a point over a completion `k = K_v` gives the local covers at `v` directly (step L0
of #557), with no base change of `X` or `𝒥` to `k`. That `C_N` is a smooth projective geometrically integral curve when
`char k = 0` and `N ≥ 1` is a theorem about the Abel map, not part of the construction.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory TauCeti.AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace SectionConjecture.LocalCover

variable {K : Type} [Field K] {X : SmoothProjCurve K} (𝒥 : X.AbelJacobiSystem)
  {k : Type} [Field k] [Algebra K k] (z : X.Point k)

variable (k) in
/-- The Jacobian `A = J_k` over `k`, where the Abel–Jacobi maps of `𝒥` at `k`-points land. -/
abbrev jac : AbelianVariety k := 𝒥.J.baseChange k

/-- The Abel embedding `ι : X_k → A` based at `z` (draft §2 l.6). -/
abbrev abelEmbedding : X.baseChange k ⟶ (jac 𝒥 k).toOver := 𝒥.abelJacobi k z

variable (k) in
/-- Multiplication by `N` on `A`. -/
abbrev mulMap (N : ℕ) : (jac 𝒥 k).toOver ⟶ (jac 𝒥 k).toOver :=
  AbelianVariety.Hom.toOverHom (AbelianVariety.mulBy (jac 𝒥 k) N)

variable (k) in
theorem mulMap_mul (N d : ℕ) : mulMap 𝒥 k (N * d) = mulMap 𝒥 k d ≫ mulMap 𝒥 k N := by
  rw [mulMap, mulMap, mulMap, Nat.cast_mul, AbelianVariety.mulBy_mul,
    AbelianVariety.Hom.toOverHom_comp]

variable (k) in
theorem mulMap_one : mulMap 𝒥 k 1 = 𝟙 _ := by
  rw [mulMap, Nat.cast_one, AbelianVariety.mulBy_one, AbelianVariety.Hom.toOverHom_id]

/-- The Abel embedding sends `z` to the origin. -/
theorem basePoint_abelEmbedding : z ≫ abelEmbedding 𝒥 z = η[(jac 𝒥 k).toOver] :=
  (𝒥.isAlbanese k z).comp_eq_one

/-- **The cover `C_N = X ×_{A,[N]} A`** (draft §2 l.10, where `N = M p^n`): the fibre product of
the Abel embedding and multiplication by `N`. -/
def cover (N : ℕ) : Over (Spec (.of k)) :=
  pullback (abelEmbedding 𝒥 z) (mulMap 𝒥 k N)

/-- The projection `C_N → X`, `(x, u) ↦ x`. -/
def toCurve (N : ℕ) : cover 𝒥 z N ⟶ X.baseChange k :=
  pullback.fst _ _

/-- The projection `C_N → A`, `(x, u) ↦ u`. -/
def toJac (N : ℕ) : cover 𝒥 z N ⟶ (jac 𝒥 k).toOver :=
  pullback.snd _ _

/-- The defining square: `ι(x) = [N] u`. -/
theorem toCurve_abelEmbedding (N : ℕ) :
    toCurve 𝒥 z N ≫ abelEmbedding 𝒥 z = toJac 𝒥 z N ≫ mulMap 𝒥 k N :=
  pullback.condition

@[ext]
theorem hom_ext {N : ℕ} {Y : Over (Spec (.of k))} {f g : Y ⟶ cover 𝒥 z N}
    (h₁ : f ≫ toCurve 𝒥 z N = g ≫ toCurve 𝒥 z N) (h₂ : f ≫ toJac 𝒥 z N = g ≫ toJac 𝒥 z N) :
    f = g :=
  pullback.hom_ext h₁ h₂

/-- **The map `C_N → C_{N'}`**, `(x, u) ↦ (x, [d] u)`, for `N = N' * d` (the draft's `π_{nb}`). -/
def map {N N' d : ℕ} (h : N = N' * d) : cover 𝒥 z N ⟶ cover 𝒥 z N' :=
  pullback.lift (toCurve 𝒥 z N) (toJac 𝒥 z N ≫ mulMap 𝒥 k d) (by
    rw [toCurve_abelEmbedding, Category.assoc, ← mulMap_mul, h])

@[reassoc (attr := simp)]
theorem map_toCurve {N N' d : ℕ} (h : N = N' * d) :
    map 𝒥 z h ≫ toCurve 𝒥 z N' = toCurve 𝒥 z N :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem map_toJac {N N' d : ℕ} (h : N = N' * d) :
    map 𝒥 z h ≫ toJac 𝒥 z N' = toJac 𝒥 z N ≫ mulMap 𝒥 k d :=
  pullback.lift_snd _ _ _

/-- The maps compose: `C_N → C_{N'} → C_{N''}` is the map for the product of the degrees. -/
theorem map_comp {N N' N'' d d' : ℕ} (h : N = N' * d) (h' : N' = N'' * d') :
    map 𝒥 z h ≫ map 𝒥 z h' = map 𝒥 z (show N = N'' * (d' * d) by rw [h, h', mul_assoc]) := by
  ext
  · simp
  · simp [mulMap_mul]

/-- For `d = 1` the map is the identity. -/
theorem map_one {N : ℕ} (h : N = N * 1) : map 𝒥 z h = 𝟙 _ := by
  ext
  · simp
  · simp [mulMap_one]

/-- **The point `o_N = (z, 0)`** of `C_N` (draft §2 l.16). -/
def basePoint (N : ℕ) : 𝟙_ (Over (Spec (.of k))) ⟶ cover 𝒥 z N :=
  pullback.lift z η[(jac 𝒥 k).toOver] (by
    rw [basePoint_abelEmbedding, IsMonHom.one_hom])

@[reassoc (attr := simp)]
theorem basePoint_toCurve (N : ℕ) : basePoint 𝒥 z N ≫ toCurve 𝒥 z N = z :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem basePoint_toJac (N : ℕ) : basePoint 𝒥 z N ≫ toJac 𝒥 z N = η[(jac 𝒥 k).toOver] :=
  pullback.lift_snd _ _ _

/-- The points `o_N` are compatible: `π(o_N) = o_{N'}`. -/
@[reassoc (attr := simp)]
theorem basePoint_map {N N' d : ℕ} (h : N = N' * d) :
    basePoint 𝒥 z N ≫ map 𝒥 z h = basePoint 𝒥 z N' := by
  ext
  · simp
  · simp [IsMonHom.one_hom]

/-! ### The draft's indexing -/

/-- The draft's `C_n = X ×_{A,[M p^n]} A`. -/
abbrev level (M p n : ℕ) : Over (Spec (.of k)) := cover 𝒥 z (M * p ^ n)

theorem level_eq (M p : ℕ) {b n : ℕ} (h : b ≤ n) : M * p ^ n = M * p ^ b * p ^ (n - b) := by
  rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' h]

/-- The draft's `π_{nb} : C_n → C_b`, `(x, u) ↦ (x, [p^{n-b}] u)` for `b ≤ n`. -/
def levelMap (M p : ℕ) {b n : ℕ} (h : b ≤ n) : level 𝒥 z M p n ⟶ level 𝒥 z M p b :=
  map 𝒥 z (level_eq M p h)

/-- `π_{bb}` is the identity. -/
theorem levelMap_self (M p b : ℕ) : levelMap 𝒥 z M p (le_refl b) = 𝟙 _ := by
  rw [levelMap]
  ext
  · simp
  · simp [mulMap_one]

/-- `π_{nb} ∘ π_{mn} = π_{mb}`. -/
theorem levelMap_comp (M p : ℕ) {b n m : ℕ} (hbn : b ≤ n) (hnm : n ≤ m) :
    levelMap 𝒥 z M p hnm ≫ levelMap 𝒥 z M p hbn = levelMap 𝒥 z M p (hbn.trans hnm) := by
  rw [levelMap, levelMap, levelMap, map_comp]
  ext
  · simp
  · rw [map_toJac, map_toJac, ← pow_add, show n - b + (m - n) = m - b by omega]

/-- The points `o_n` are compatible: `π_{nb}(o_n) = o_b`. -/
@[reassoc (attr := simp)]
theorem basePoint_levelMap (M p : ℕ) {b n : ℕ} (h : b ≤ n) :
    basePoint 𝒥 z (M * p ^ n) ≫ levelMap 𝒥 z M p h = basePoint 𝒥 z (M * p ^ b) :=
  basePoint_map 𝒥 z _

end SectionConjecture.LocalCover
