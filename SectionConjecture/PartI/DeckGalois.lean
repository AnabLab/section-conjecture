import SectionConjecture.PartI.MetroTower
import SectionConjecture.PartI.LocalCoverDeck
import SectionConjecture.Standard.AbelianCoverPullback
import SectionConjecture.Foundations.GaloisConjugate
import SectionConjecture.Foundations.GaloisDescentEnd
import OAI.NumberTheory.ShaAV.Pow.Points

/-!
# The deck transformations of `C_{n,K̄}/X_{K̄}` are determined by `π_n` and `φ_n`

Draft §5, splitglobal.tex l.11–12 and l.50–54. A `CoverTower` (PartI/MetroTower.lean) gives,
for each `n`, the cover `π_n : C_n → X` over `K`, a `p^n`-th root `φ_n : C_{n,K̄} → J_X` of the
Abel map `AJ_{x₀} ∘ π_n`, and deck transformations `τ_n(t)` of `C_{n,K̄}` over `X_{K̄}`, one for
each `t ∈ T_n = J_X[p^n](K̄)`, with `φ_n ∘ τ_n(t) = φ_n + t`. Here are the three geometric facts
that show these deck transformations are compatible with `Gal(K̄/K)`
(`CoverTower.galoisConjAut_τ` in PartI/RetainedFactor.lean):

* `eq_toSpecOver_comp_of_pow_eq_one`: a morphism from an integral scheme over an algebraically
  closed field `k ⊇ K` to an abelian variety over `K`, killed by some `N > 0`, is constant. In
  characteristic zero torsion points over the function field are already defined over `k`
  (`SAV.PowAPI.desc`), and a morphism is determined at the generic point.
* `CoverTower.eq_τ_hom`: an endomorphism `δ` of `C_{n,K̄}` over `X_{K̄}` with `φ_n ∘ δ = φ_n + t`
  is `τ_n(t)`. This holds because `C_{n,K̄}` is the pullback of `[p^n]` by the Abel map
  (`Standard.exists_iso_cover_of_coverField`).
* `CoverTower.exists_galoisConjOver_comp_φ`: precomposing `φ_n` with `σ ∈ Gal(K̄/K)` changes it
  by a constant, because `σ` moves the base point of the Abel map (`abelJacobi_translate`) and
  `J_X(K̄)` is divisible (`SAV.PowAPI.surj`).

Here `galoisConjOver σ W` is `galoisConj W σ = id_W × Spec σ` on `W_{K̄}`, as a morphism over
`K`, so that it can be composed with maps such as `φ_n` that are defined over `K` only.
-/

noncomputable section

namespace SectionConjecture

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.AbelianVariety
open scoped CategoryTheory.MonObj

variable {K : Type} [Field K]

section Constancy

variable {k : Type} [Field k] [Algebra K k]

local notation "sk" => Spec.map (CommRingCat.ofHom (algebraMap K k))

/-- **Torsion-valued maps from an integral scheme are constant.** Let `k ⊇ K` be algebraically
closed and `Y` an integral scheme over `k`. A morphism `h : Y → A` over `K` to an abelian variety
`A` over `K` with `h ^ N = 1`, for some `N > 0`, factors through `Spec k`.

Proof. At the generic point `ξ : Spec k(Y) → Y`, `ξ ≫ h` is an `N`-torsion point of `A` over the
function field `k(Y)`. Torsion points over `k(Y)` all come from torsion points over the
algebraically closed field `k` (`SAV.PowAPI.desc`, characteristic `0`), so `ξ ≫ h = ξ ≫ c` for the
constant map `c` at some `d ∈ A(k)`. Then `h = c`, since `ξ` is dominant, `Y` is reduced and `A` is
separated (`ext_of_isDominant_of_isSeparated`). -/
theorem eq_toSpecOver_comp_of_pow_eq_one [CharZero K] [IsAlgClosed k] (A : AbelianVariety K)
    {Y : Over (Spec (.of k))} [IsIntegral Y.left] {N : ℕ} (hN : 0 < N)
    (h : (Over.map sk).obj Y ⟶ A.toOver) (hh : h ^ N = 1) :
    ∃ d : SAV.spec K k ⟶ A.toOver, h = toSpecOver Y ≫ d := by
  let g₀ : Spec Y.left.functionField ⟶ Y.left := Y.left.fromSpecStalk (genericPoint Y.left)
  let i : CommRingCat.of k ⟶ Y.left.functionField := Spec.preimage (g₀ ≫ Y.hom)
  let L : Type := Y.left.functionField
  let _ : Algebra k L := i.hom.toAlgebra
  let _ : Algebra K L := (i.hom.comp (algebraMap K k)).toAlgebra
  have : IsScalarTower K k L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let f : k →ₐ[K] L := IsScalarTower.toAlgHom K k L
  have hg : g₀ ≫ Y.hom = Spec.map (CommRingCat.ofHom (algebraMap k L)) :=
    (Spec.map_preimage (g₀ ≫ Y.hom)).symm
  let g : SAV.spec K L ⟶ (Over.map sk).obj Y := Over.homMk g₀ (by
    change g₀ ≫ Y.hom ≫ sk = Spec.map (CommRingCat.ofHom (algebraMap K L))
    rw [← Category.assoc, hg, ← Spec.map_comp, ← CommRingCat.ofHom_comp])
  have hgs : g ≫ toSpecOver Y = SAV.specMap f := by
    ext1
    exact hg
  let x : (ofTC A).Point L := Additive.ofMul (g ≫ h)
  have hx : N • x = 0 := by
    change Additive.ofMul ((g ≫ h) ^ N) = Additive.ofMul 1
    exact congrArg Additive.ofMul (by rw [← MonObj.comp_pow, hh, MonObj.comp_one])
  obtain ⟨y, -, hy⟩ := SAV.PowAPI.desc (ofTC A) hN f x hx
  let d : SAV.spec K k ⟶ A.toOver := Additive.toMul (show Additive (SAV.spec K k ⟶ A.toOver) from y)
  have hy' : SAV.specMap f ≫ d = g ≫ h := congrArg Additive.toMul hy
  refine ⟨d, ?_⟩
  have : IsDominant g₀ := by
    refine ⟨Dense.mono (s₁ := {genericPoint Y.left}) ?_ ?_⟩
    · rintro _ rfl
      exact ⟨_, Scheme.fromSpecStalk_closedPoint⟩
    · rw [dense_iff_closure_eq]
      exact genericPoint_closure _
  have : IsReduced ((Over.map sk).obj Y).left := inferInstanceAs (IsReduced Y.left)
  ext1
  refine ext_of_isDominant_of_isSeparated A.toOver.hom ?_ g₀ ?_
  · rw [Over.w h, Over.w (toSpecOver Y ≫ d)]
  · change (g ≫ h).left = (g ≫ toSpecOver Y ≫ d).left
    rw [← Category.assoc, hgs, hy']

end Constancy

section GaloisOver

open Standard (galoisConj baseChangeField)

variable {L : Type} [Field L] [Algebra K L]

local notation "sL" => Spec.map (CommRingCat.ofHom (algebraMap K L))

/-- `galoisConj W σ = id_W × Spec σ` on `W_L`, as an automorphism over `K` of `W_L` viewed over
`K`. -/
def galoisConjOver (σ : L ≃ₐ[K] L) (W : Over (Spec (.of K))) :
    (Over.map sL).obj (baseChangeField L W) ⟶ (Over.map sL).obj (baseChangeField L W) :=
  Over.homMk (galoisConj W σ) (by
    change galoisConj W σ ≫ pullback.snd W.hom sL ≫ sL = pullback.snd W.hom sL ≫ sL
    rw [Standard.galoisConj_snd_assoc, Standard.spec_map_galois_comp])

@[simp]
theorem galoisConjOver_left (σ : L ≃ₐ[K] L) (W : Over (Spec (.of K))) :
    (galoisConjOver σ W).left = galoisConj W σ :=
  rfl

theorem galoisConjOver_mul_inv (σ : L ≃ₐ[K] L) (W : Over (Spec (.of K))) :
    galoisConjOver σ W ≫ galoisConjOver σ⁻¹ W = 𝟙 _ := by
  ext1
  exact Standard.galoisConj_mul_inv W σ

theorem map_galoisConjHom (σ : L ≃ₐ[K] L) {W V : Over (Spec (.of K))}
    (g : baseChangeField L W ⟶ baseChangeField L V) :
    (Over.map sL).map (galoisConjHom σ g) =
      galoisConjOver σ W ≫ (Over.map sL).map g ≫ galoisConjOver σ⁻¹ V := by
  ext1
  rfl

@[reassoc]
theorem galoisConjOver_toSpecOver (σ : L ≃ₐ[K] L) (W : Over (Spec (.of K))) :
    galoisConjOver σ W ≫ toSpecOver _ = toSpecOver _ ≫ SAV.specMap σ.toAlgHom := by
  ext1
  exact Standard.galoisConj_snd W σ

@[reassoc]
theorem map_toSpecOver {W V : Over (Spec (.of L))} (g : W ⟶ V) :
    (Over.map sL).map g ≫ toSpecOver V = toSpecOver W := by
  ext1
  exact Over.w g

@[reassoc]
theorem galoisConjOver_naturality (σ : L ≃ₐ[K] L) {W V : Over (Spec (.of K))} (h : W ⟶ V) :
    galoisConjOver σ W ≫ (Over.map sL).map ((Over.pullback sL).map h) =
      (Over.map sL).map ((Over.pullback sL).map h) ≫ galoisConjOver σ V := by
  ext1
  exact galoisConj_naturality h σ

/-- `Spec L` over `K`, as the image of the unit over `L`. -/
def specUnit : SAV.spec K L ⟶ (Over.map sL).obj (𝟙_ (Over (Spec (.of L)))) :=
  Over.homMk (𝟙 _) (by simp)

@[reassoc]
theorem map_toUnit_unitSpec (W : Over (Spec (.of L))) :
    (Over.map sL).map (toUnit W) ≫ LocalCover.unitSpec = toSpecOver W := by
  ext1
  simp [LocalCover.unitSpec, toSpecOver]

theorem map_toUnit (W : Over (Spec (.of L))) :
    (Over.map sL).map (toUnit W) = toSpecOver W ≫ specUnit := by
  ext1
  simp [specUnit, toSpecOver]

theorem toJacOver_div {X : SmoothProjCurve K} (𝒥 : X.AbelJacobiSystem) {W : Over (Spec (.of L))}
    (a b : W ⟶ (LocalCover.jac 𝒥 L).toOver) :
    LocalCover.toJacOver 𝒥 (a / b) = LocalCover.toJacOver 𝒥 a / LocalCover.toJacOver 𝒥 b := by
  rw [eq_div_iff_mul_eq', ← LocalCover.toJacOver_mul, div_mul_cancel]

/-- A constant map into `J_L` gives a constant map into `J`. -/
theorem toJacOver_toUnit_comp {X : SmoothProjCurve K} (𝒥 : X.AbelJacobiSystem)
    (W : Over (Spec (.of L))) (w : 𝟙_ (Over (Spec (.of L))) ⟶ (LocalCover.jac 𝒥 L).toOver) :
    LocalCover.toJacOver 𝒥 (toUnit W ≫ w) =
      toSpecOver W ≫ specUnit ≫ LocalCover.toJacOver 𝒥 w := by
  rw [LocalCover.toJacOver_comp, map_toUnit, Category.assoc]

/-- **The `σ`-conjugate of the Abel–Jacobi map**, viewed over `K`: precomposing with
`galoisConj σ` gives the Abel–Jacobi map at the conjugate base point
(`galoisConj_abelJacobi`). -/
theorem galoisConjOver_toJacOver_abelJacobi {X : SmoothProjCurve K} (𝒥 : X.AbelJacobiSystem)
    (σ : L ≃ₐ[K] L) (y : X.Point L) :
    galoisConjOver σ X.toOver ≫ LocalCover.toJacOver 𝒥 (𝒥.abelJacobi L y) =
      LocalCover.toJacOver 𝒥 (𝒥.abelJacobi L (galoisConjPoint σ y)) := by
  rw [LocalCover.toJacOver_eq, LocalCover.toJacOver_eq]
  ext1
  change galoisConj X.toOver σ ≫ (𝒥.abelJacobi L y).left ≫ _ = (𝒥.abelJacobi L _).left ≫ _
  rw [← Category.assoc]
  refine (congrArg (· ≫ _) (SmoothProjCurve.AbelJacobiSystem.galoisConj_abelJacobi σ 𝒥 y _
    (galoisConjPoint_left_galoisConj σ y))).trans ?_
  rw [Category.assoc]
  congr 1
  simp

end GaloisOver

theorem isIntegral_baseChange_left (X : SmoothProjCurve K) (k : Type) [Field k] [Algebra K k] :
    IsIntegral (X.baseChange k).left :=
  have : GeometricallyIntegral (X.baseChange k).hom :=
    inferInstanceAs (GeometricallyIntegral (pullback.snd X.toOver.hom _))
  GeometricallyIntegral.isIntegral_of_subsingleton (X.baseChange k).hom

local notation "K̄" => AlgebraicClosure K
local notation "sK̄" => Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))

namespace CoverTower

variable {F : Type} [Field F] [Algebra K F] {f : GK K F → Pi1 K F} {p : ℕ} [Fact p.Prime]
  (𝒞 : CoverTower f p)

/-- The point of `J_X` over `K̄` given by `t ∈ T_n = J_X[p^n]`, as a morphism over `K`. -/
abbrev deckPt {n : ℕ} (t : 𝒞.Deck n) : SAV.spec K K̄ ⟶ 𝒞.𝒥X.J.toOver :=
  Additive.toMul ((Multiplicative.toAdd t : TateModuleLevel p ((ofTC 𝒞.𝒥X.J).Point K̄) n) :
    (ofTC 𝒞.𝒥X.J).Point K̄)

/-- **The `σ`-conjugate of `φ_n` differs from `φ_n` by a constant.** Over `K̄`,
`φ_n ∘ σ` is a `p^n`-th root of `AJ_{x₀} ∘ π_n ∘ σ = AJ_{σ x₀} ∘ π_n`
(`galoisConjOver_toJacOver_abelJacobi`), and `AJ_{σ x₀} = AJ_{x₀} - [σ x₀ - x₀]`
(`abelJacobi_translate`). Choose `d ∈ J_X(K̄)` with `p^n d = -[σ x₀ - x₀]` (`SAV.PowAPI.surj`);
then `φ_n ∘ σ - φ_n - d` is killed by `p^n`, so it is constant
(`eq_toSpecOver_comp_of_pow_eq_one`). -/
theorem exists_galoisConjOver_comp_φ [CharZero K] (σ : K̄ ≃ₐ[K] K̄) (n : ℕ) :
    ∃ c : SAV.spec K K̄ ⟶ 𝒞.𝒥X.J.toOver,
      galoisConjOver σ (𝒞.C n).toOver ≫ 𝒞.φ n = 𝒞.φ n * (toSpecOver _ ≫ c) := by
  have := isIntegral_baseChange_left (𝒞.C n) K̄
  have hN : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
  set y' := galoisConjPoint σ 𝒞.x₀
  set c₁ : SAV.spec K K̄ ⟶ 𝒞.𝒥X.J.toOver :=
    specUnit ≫ LocalCover.toJacOver 𝒞.𝒥X (y' ≫ 𝒞.𝒥X.abelJacobi K̄ 𝒞.x₀)
  have hφN : 𝒞.φ n ^ p ^ n = LocalCover.toJacOver 𝒞.𝒥X
      ((baseChangeOver K K̄).map (𝒞.π n) ≫ 𝒞.𝒥X.abelJacobi K̄ 𝒞.x₀) := by
    rw [𝒞.φ_pow, LocalCover.toJacOver_eq]
  have h1 : galoisConjOver σ (𝒞.C n).toOver ≫ LocalCover.toJacOver 𝒞.𝒥X
      ((baseChangeOver K K̄).map (𝒞.π n) ≫ 𝒞.𝒥X.abelJacobi K̄ 𝒞.x₀) =
      LocalCover.toJacOver 𝒞.𝒥X ((baseChangeOver K K̄).map (𝒞.π n) ≫
        𝒞.𝒥X.abelJacobi K̄ 𝒞.x₀) * (toSpecOver _ ≫ c₁)⁻¹ := by
    conv_lhs => rw [LocalCover.toJacOver_comp, ← Category.assoc, galoisConjOver_naturality,
      Category.assoc, galoisConjOver_toJacOver_abelJacobi, ← LocalCover.toJacOver_comp,
      𝒞.𝒥X.abelJacobi_translate K̄ 𝒞.x₀ y', GrpObj.comp_div, comp_toUnit_assoc, toJacOver_div,
      toJacOver_toUnit_comp, div_eq_mul_inv]
  have hpow : (galoisConjOver σ (𝒞.C n).toOver ≫ 𝒞.φ n) ^ p ^ n =
      𝒞.φ n ^ p ^ n * (toSpecOver _ ≫ c₁)⁻¹ := by
    rw [← MonObj.comp_pow, hφN, h1]
  obtain ⟨d, hd⟩ := SAV.PowAPI.surj (ofTC 𝒞.𝒥X.J) K̄ hN
    (Additive.ofMul c₁⁻¹ : (ofTC 𝒞.𝒥X.J).Point K̄)
  let d' : SAV.spec K K̄ ⟶ 𝒞.𝒥X.J.toOver :=
    Additive.toMul (show Additive (SAV.spec K K̄ ⟶ 𝒞.𝒥X.J.toOver) from d)
  have hd' : d' ^ p ^ n = c₁⁻¹ := congrArg Additive.toMul hd
  obtain ⟨d'', hd''⟩ := eq_toSpecOver_comp_of_pow_eq_one 𝒞.𝒥X.J hN
    ((galoisConjOver σ (𝒞.C n).toOver ≫ 𝒞.φ n) / (𝒞.φ n * (toSpecOver _ ≫ d'))) (by
      rw [div_pow, mul_pow, ← MonObj.comp_pow d' _ (toSpecOver _), hd', GrpObj.comp_inv, hpow,
        div_self'])
  refine ⟨d' * d'', ?_⟩
  rw [div_eq_iff_eq_mul] at hd''
  rw [hd'', MonObj.comp_mul, mul_comm (toSpecOver _ ≫ d''), mul_assoc]

/-- **The deck transformations are determined by `π_n` and `φ_n`.** If `δ` is an endomorphism
of `C_{n,K̄}` over `X_{K̄}` with `φ_n ∘ δ = φ_n + t`, then `δ = τ_n(t)`.

Proof. `C_{n,K̄}` is the pullback of `[p^n]` by `AJ_{x₀}`
(`Standard.exists_iso_cover_of_coverField`), with second projection `φ'`. Both `φ_n` and `φ'` are
`p^n`-th roots of `AJ_{x₀} ∘ π_n`, so they differ by a constant
(`eq_toSpecOver_comp_of_pow_eq_one`). Hence on the pullback `δ` and `τ_n(t)` both become the
translation by `t` (`LocalCover.hom_ext`). -/
theorem eq_τ_hom [CharZero K] (hF : IsCurveFunctionField K F) (hcont : Continuous f)
    (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h n, f (g * h) * (f g * f h)⁻¹ ∈ abelianLevel K F p n) (n : ℕ) (t : 𝒞.Deck n)
    (δ : (𝒞.C n).baseChange K̄ ⟶ (𝒞.C n).baseChange K̄)
    (hπ : δ ≫ (baseChangeOver K K̄).map (𝒞.π n) = (baseChangeOver K K̄).map (𝒞.π n))
    (hφ : (Over.map sK̄).map δ ≫ 𝒞.φ n = 𝒞.φ n * (toSpecOver _ ≫ 𝒞.deckPt t)) :
    δ = (𝒞.τ n t).hom := by
  have := isIntegral_baseChange_left (𝒞.C n) K̄
  have hN : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
  obtain ⟨e, he⟩ := Standard.exists_iso_cover_of_coverField hF f hcont hres p n
    (fun g h ↦ hab g h n) 𝒞.X 𝒞.ηX ⟨𝒞.flat_ηX, 𝒞.mono_ηX⟩ 𝒞.𝒥X (𝒞.C n) (𝒞.ηC n)
    ⟨𝒞.flat_ηC n, 𝒞.mono_ηC n⟩ (𝒞.π n) (𝒞.ηC_π n) 𝒞.x₀
  have hφ' : LocalCover.toJacOver 𝒞.𝒥X (e.hom ≫ LocalCover.toJac 𝒞.𝒥X 𝒞.x₀ (p ^ n)) ^ p ^ n =
      𝒞.φ n ^ p ^ n := by
    rw [𝒞.φ_pow, ← LocalCover.toJacOver_pow, ← LocalCover.comp_mulMap, Category.assoc,
      ← LocalCover.toCurve_abelEmbedding, ← Category.assoc, he, LocalCover.toJacOver_eq]
  obtain ⟨c, hc⟩ := eq_toSpecOver_comp_of_pow_eq_one 𝒞.𝒥X.J hN
    (LocalCover.toJacOver 𝒞.𝒥X (e.hom ≫ LocalCover.toJac 𝒞.𝒥X 𝒞.x₀ (p ^ n)) / 𝒞.φ n)
    (by rw [div_pow, hφ', div_self'])
  rw [div_eq_iff_eq_mul'] at hc
  have key : ∀ δ' : (𝒞.C n).baseChange K̄ ⟶ (𝒞.C n).baseChange K̄,
      δ' ≫ (baseChangeOver K K̄).map (𝒞.π n) = (baseChangeOver K K̄).map (𝒞.π n) →
      (Over.map sK̄).map δ' ≫ 𝒞.φ n = 𝒞.φ n * (toSpecOver _ ≫ 𝒞.deckPt t) →
      e.inv ≫ δ' ≫ e.hom = LocalCover.translate 𝒞.𝒥X 𝒞.x₀ _
        (LocalCover.jacPoint_pow_eq_one 𝒞.𝒥X (Multiplicative.toAdd t)) := by
    intro δ' h1 h2
    refine LocalCover.hom_ext 𝒞.𝒥X 𝒞.x₀ ?_ ?_
    · rw [LocalCover.translate_toCurve, Category.assoc, Category.assoc, he, h1, ← he,
        Iso.inv_hom_id_assoc]
    · rw [LocalCover.translate_toJac]
      apply ((Over.mapPullbackAdj sK̄).homEquiv _ _).symm.injective
      change LocalCover.toJacOver 𝒞.𝒥X _ = LocalCover.toJacOver 𝒞.𝒥X _
      have hinv : LocalCover.toJacOver 𝒞.𝒥X (LocalCover.toJac 𝒞.𝒥X 𝒞.x₀ (p ^ n)) =
          (Over.map sK̄).map e.inv ≫
            LocalCover.toJacOver 𝒞.𝒥X (e.hom ≫ LocalCover.toJac 𝒞.𝒥X 𝒞.x₀ (p ^ n)) := by
        rw [← LocalCover.toJacOver_comp, Iso.inv_hom_id_assoc]
      have hδ' : (Over.map sK̄).map δ' ≫ (𝒞.φ n * (toSpecOver _ ≫ c)) =
          (𝒞.φ n * (toSpecOver _ ≫ c)) * (toSpecOver _ ≫ 𝒞.deckPt t) := by
        rw [MonObj.comp_mul, h2, map_toSpecOver_assoc, mul_right_comm]
      rw [Category.assoc, Category.assoc, LocalCover.toJacOver_comp, LocalCover.toJacOver_comp,
        LocalCover.toJacOver_mul, LocalCover.toJacOver_jacPoint, map_toUnit_unitSpec_assoc, hinv,
        hc, hδ', MonObj.comp_mul, map_toSpecOver_assoc]
  have h := (key δ hπ hφ).trans (key _ (𝒞.τ_π n t) (𝒞.τ_φ n t)).symm
  simpa using congrArg (fun z ↦ e.hom ≫ z ≫ e.inv) h

end CoverTower

end SectionConjecture
