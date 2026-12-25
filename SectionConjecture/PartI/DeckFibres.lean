import SectionConjecture.PartI.DeckGalois
import SectionConjecture.PartI.GenericAbel

/-!
# The deck group acts transitively on the geometric fibres of `C_n → X`

Draft §5, splitglobal.tex l.9–12, and layerfinite.tex l.41–44 ("the geometric covers are
pullbacks of multiplication by `p^n` by the Abel maps"). A `CoverTower` gives the cover
`π_n : C_n → X` and deck transformations `τ_n(t)` of `C_{n,K̄}` over `X_{K̄}`, one for each
`t ∈ T_n = J_X[p^n](K̄)`. Two points of `C_{n,K̄}` over a field `L ⊇ K̄` with the same image in
`X` differ by one of them (`CoverTower.exists_τ_of_comp_π_eq`).
-/

noncomputable section

namespace SectionConjecture

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.AbelianVariety
open scoped CategoryTheory.MonObj

variable {K F : Type} [Field K] [Field F] [Algebra K F]

local notation "K̄" => AlgebraicClosure K
local notation "sK̄" => Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))

namespace CoverTower

variable {f : GK K F → Pi1 K F} {p : ℕ} [Fact p.Prime] (𝒞 : CoverTower f p)

/-- **Points of `C_{n,K̄}` are determined by their images in `X_{K̄}` and under `φ_n`.** Two
morphisms `z, z' : Y → C_{n,K̄}` over `K̄` with `π_n ∘ z = π_n ∘ z'` and `φ_n ∘ z = φ_n ∘ z'` are
equal.

Proof. `C_{n,K̄}` is the pullback of `[p^n]` by `AJ_{x₀}`
(`Standard.exists_iso_cover_of_coverField`), with second projection `φ'`. Both `φ_n` and `φ'` are
`p^n`-th roots of `AJ_{x₀} ∘ π_n`, so they differ by a constant
(`eq_toSpecOver_comp_of_pow_eq_one`), as in `eq_τ_hom`. So `z` and `z'` have the same two
coordinates on the pullback (`LocalCover.hom_ext`). -/
theorem hom_ext_π_φ [CharZero K] (hF : IsCurveFunctionField K F) (hcont : Continuous f)
    (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h n, f (g * h) * (f g * f h)⁻¹ ∈ abelianLevel K F p n) (n : ℕ)
    {Y : Over (Spec (.of K̄))} {z z' : Y ⟶ (𝒞.C n).baseChange K̄}
    (hπ : z ≫ (baseChangeOver K K̄).map (𝒞.π n) = z' ≫ (baseChangeOver K K̄).map (𝒞.π n))
    (hφ : (Over.map sK̄).map z ≫ 𝒞.φ n = (Over.map sK̄).map z' ≫ 𝒞.φ n) : z = z' := by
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
  rw [← cancel_mono e.hom]
  refine LocalCover.hom_ext 𝒞.𝒥X 𝒞.x₀ ?_ ?_
  · rw [Category.assoc, Category.assoc, he, hπ]
  · apply ((Over.mapPullbackAdj sK̄).homEquiv _ _).symm.injective
    change LocalCover.toJacOver 𝒞.𝒥X _ = LocalCover.toJacOver 𝒞.𝒥X _
    rw [Category.assoc, Category.assoc, LocalCover.toJacOver_comp 𝒞.𝒥X z,
      LocalCover.toJacOver_comp 𝒞.𝒥X z', hc, MonObj.comp_mul, MonObj.comp_mul, hφ,
      map_toSpecOver_assoc, map_toSpecOver_assoc]

/-- **The deck group acts transitively on the geometric fibres of `C_n → X`** (splitglobal.tex
l.9–12). Let `L` be a field over `K̄` through `κ`, and `y₁`, `y₂` two `L`-points of `C_n` with the
same image in `X`. Then, as `L`-points of `C_{n,K̄}`, `y₂ = τ_n(t) ∘ y₁` for some `t ∈ T_n`.

Proof. View `y₁`, `y₂` as morphisms `z₁, z₂ : Spec L → C_{n,K̄}` over `K̄`. They have the same
image in `X_{K̄}`, so `φ_n ∘ z₁` and `φ_n ∘ z₂` have the same `p^n`-th power `AJ_{x₀} ∘ π_n ∘ z_i`
(`φ_pow`). Their difference is a `p^n`-torsion point of `J_X` over `L`, so it comes from some
`t ∈ J_X(K̄)` (`eq_toSpecOver_comp_of_pow_eq_one`), which is `p^n`-torsion as `J_X(K̄) → J_X(L)`
is injective (`PointKummer.map_injective`). Then `τ_n(t) ∘ z₁` and `z₂` have the same image in
`X_{K̄}` (`τ_π`) and the same value `φ_n ∘ z₁ + t` under `φ_n` (`τ_φ`), so they are equal
(`hom_ext_π_φ`). -/
theorem exists_τ_of_comp_π_eq [CharZero K] (hF : IsCurveFunctionField K F) (hcont : Continuous f)
    (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h n, f (g * h) * (f g * f h)⁻¹ ∈ abelianLevel K F p n) (n : ℕ)
    {L : Type} [Field L] [Algebra K L] (κ : K̄ →ₐ[K] L)
    (y₁ y₂ : SAV.spec K L ⟶ (𝒞.C n).toOver) (h : y₁ ≫ 𝒞.π n = y₂ ≫ 𝒞.π n) :
    ∃ t : 𝒞.Deck n, baseChangePoint κ y₂ = baseChangePoint κ y₁ ≫ (𝒞.τ n t).hom.left := by
  have hN : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
  -- `Spec L` over `K̄` through `κ`.
  let Y : Over (Spec (.of K̄)) := Over.mk (SAV.specMap κ).left
  have : IsIntegral Y.left := inferInstanceAs (IsIntegral (Spec (.of L)))
  let z (y : SAV.spec K L ⟶ (𝒞.C n).toOver) : Y ⟶ (𝒞.C n).baseChange K̄ :=
    Over.homMk (baseChangePoint κ y) (pullback.lift_snd _ _ _)
  have hπ : z y₁ ≫ (baseChangeOver K K̄).map (𝒞.π n) =
      z y₂ ≫ (baseChangeOver K K̄).map (𝒞.π n) := by
    ext1
    change baseChangePoint κ y₁ ≫ ((baseChangeOver K K̄).map (𝒞.π n)).left =
      baseChangePoint κ y₂ ≫ ((baseChangeOver K K̄).map (𝒞.π n)).left
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, pullback_map_left_fst, baseChangePoint,
        baseChangePoint, pullback.lift_fst_assoc, pullback.lift_fst_assoc]
      exact congrArg CommaMorphism.left h
    · rw [Category.assoc, Category.assoc, pullback_map_left_snd]
      simp only [baseChangePoint, pullback.lift_snd]
  let v (y : SAV.spec K L ⟶ (𝒞.C n).toOver) := (Over.map sK̄).map (z y) ≫ 𝒞.φ n
  have hv : v y₁ ^ p ^ n = v y₂ ^ p ^ n := by
    have hφp : 𝒞.φ n ^ p ^ n = LocalCover.toJacOver 𝒞.𝒥X
        ((baseChangeOver K K̄).map (𝒞.π n) ≫ 𝒞.𝒥X.abelJacobi K̄ 𝒞.x₀) := by
      rw [𝒞.φ_pow, LocalCover.toJacOver_eq]
    simp only [v, ← MonObj.comp_pow, hφp, ← LocalCover.toJacOver_comp]
    rw [reassoc_of% hπ]
  obtain ⟨d, hd⟩ := eq_toSpecOver_comp_of_pow_eq_one 𝒞.𝒥X.J hN (v y₂ / v y₁)
    (by rw [div_pow, hv, div_self'])
  -- `d` is a `p^n`-torsion point over `K̄`, as its image over `L` is.
  let g : SAV.spec K L ⟶ (Over.map sK̄).obj Y := Over.homMk (𝟙 _) (by
    change 𝟙 _ ≫ (SAV.specMap κ).left ≫ sK̄ = _
    rw [Category.id_comp]
    exact (SAV.specMap κ).w)
  have hg : g ≫ toSpecOver Y = SAV.specMap κ := by
    ext1
    exact Category.id_comp _
  let x : (ofTC 𝒞.𝒥X.J).Point K̄ := show Additive (SAV.spec K K̄ ⟶ 𝒞.𝒥X.J.toOver) from
    Additive.ofMul d
  have htor : (p ^ n : ℕ) • x = 0 := by
    apply PointKummer.map_injective (ofTC 𝒞.𝒥X.J) κ κ.toRingHom.injective
    rw [map_nsmul, map_zero]
    change Additive.ofMul ((SAV.specMap κ ≫ d) ^ p ^ n) = Additive.ofMul 1
    rw [← hg, Category.assoc, ← hd, ← MonObj.comp_pow, div_pow, hv, div_self', MonObj.comp_one]
  let t : 𝒞.Deck n := Multiplicative.ofAdd ⟨x, AddSubgroup.torsionBy.nsmul_iff.mpr htor⟩
  refine ⟨t, ?_⟩
  have key : z y₂ = z y₁ ≫ (𝒞.τ n t).hom := by
    refine 𝒞.hom_ext_π_φ hF hcont hres hab n ?_ ?_
    · rw [Category.assoc, 𝒞.τ_π, hπ]
    · have hτ : (Over.map sK̄).map (𝒞.τ n t).hom ≫ 𝒞.φ n =
          𝒞.φ n * (toSpecOver _ ≫ 𝒞.deckPt t) := 𝒞.τ_φ n t
      rw [Functor.map_comp, Category.assoc, hτ, MonObj.comp_mul, map_toSpecOver_assoc]
      change v y₂ = v y₁ * (toSpecOver Y ≫ d)
      rw [← hd, mul_div_cancel]
  exact congrArg CommaMorphism.left key

end CoverTower

end SectionConjecture
