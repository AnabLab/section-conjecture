import SectionConjecture.PartI.DeckEquivariance
import SectionConjecture.PartI.GenericDeck
import SectionConjecture.PartI.KummerPairs
import SectionConjecture.PartI.KummerTranslation
import SectionConjecture.PartI.RetainedComparison

/-!
# Kummer pairs and the deck action

Ingredients of `exists_deckData_isGlobalKummerPair` (`KummerComparison.lean`; draft §5,
splitglobal.tex l.9–12 and l.137–152). The comparison `V(T/p^n, m) ≅ J_n[p^m](K̄)` is "Shapiro
on the geometric group and Kummer theory on the curve" (l.141), "compatible with the deck action
up to inversion" (l.150–151). The proof has three steps: the identification
`θ_n : T/p^n ≅ J_X[p^n]` is the action of `Δ/Δ_n` on the generic point of `C_{n,K̄}`; it is
equivariant for `π₁(X)`; and translation by `t ∈ T/p^n` acts on Kummer pairs through the deck
transformation `τ_n(θ_n t)^{±1}`. The last step extends linearly from the translations to the
group ring `ℤ[T/p^n]`, which this file proves.

* `IsGlobalKummerPair.add`, `IsGlobalKummerPair.zero`, `IsGlobalKummerPair.neg`,
  `IsGlobalKummerPair.zsmul`: global Kummer pairs form a subgroup (multiply the functions `a`, add
  the divisors `D`).
* `levelDeckV_add`, `levelDeckV_zero`, `levelDeckV_zsmul`: translation on `V_{n,m}` is additive
  in `x ∈ ℤ[T_n]`; `AbelianVariety.endPointHom_toHom_add`, `AbelianVariety.endPointHom_toHom_zero`
  and `AbelianVariety.endPointHom_toHom_zsmul`: so is the point map of `x ∈ End(A_{K̄})`.
* `IsGlobalKummerPair.levelDeckV_of_single`: if pairs are compatible with the translations
  `single t 1`, they are compatible with every `x ∈ ℤ[T/p^n]`.
* `CoverTower.IsDeckLevel`: every `σ ∈ Gal(Ω/K̄ · F)` moves the generic point of `C_{n,K̄}` by
  the deck transformation `τ_n(θ_n(σ mod Δ_n))`.
* `CoverTower.exists_isDeckLevel`: there are `θT : Δ^ab ≅ T_pJ_X` and its reductions `θ_n`
  satisfying `CoverTower.IsDeckLevel` (l.9–12; S. Lang, *Abelian varieties*, Chapter VI,
  Theorem 3), from `GenericDeck.lean`.
* `CoverTower.IsDeckLevel.apply_levelAut`: such a `θ_n` is equivariant for `π₁(X)` (l.151–152).
  A lift `γ` of `y ∈ π₁(X)` acts on `T/p^n` by conjugation, and `γ σ γ⁻¹` moves the generic point
  by the Galois conjugate of `τ_n(θ_n σ)` (`CoverTower.baseChangePoint_specMap_conj` in
  `DeckEquivariance.lean`).
* `CoverTower.exists_isGlobalKummerPair_levelDeckV_single`: translation by `t` sends Kummer pairs
  to Kummer pairs through `τ_n(θ_n t)^ε`, for one sign `ε = ±1`, here `ε = 1` (l.141–151). For
  `δ ∈ Gal(Ω/K̄ · F)` over `t`, a witness `(a, D)` of `(v, w)` gives the witness `(δ⁻¹ a, δ⁻¹ D)`
  of `(t v, τ_n(θ_n t)_* w)` (`KummerTranslation.lean`).
-/

noncomputable section

namespace SectionConjecture

open CategoryTheory AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.AbelianVariety Standard.GeometricTower
open scoped Semidirect

local notation "k̄" => AlgebraicClosure

section Roots

variable {K F : Type} [Field K] [Field F] [Algebra K F]

/-- An automorphism trivial on the constants fixes every root of unity of `Ω`. -/
theorem apply_eq_of_mem_ker_res_of_pow_eq_one {σ : Gal(Ω F/F)} (hσ : σ ∈ (res K F).ker) {N : ℕ}
    (hN : 0 < N) {ξ : Ω F} (hξ : ξ ^ N = 1) : σ ξ = ξ :=
  (Standard.mem_ker_res_iff K F σ).mp hσ ξ ⟨Polynomial.X ^ N - Polynomial.C 1,
    Polynomial.X_pow_sub_C_ne_zero hN 1, by simp [hξ]⟩

end Roots

section Shapiro

variable {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F] {p : ℕ} [Fact p.Prime]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ρ : G →* ContinuousOut (GeomProP K F p)} (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ)
  (hD : IsTopologicallyFinitelyGenerated (GeomProP K F p)) (hρ : Continuous ρ) (hχ : Continuous χ)

/-- `Sh` is additive: `Sh(u + u') = Sh(u) + Sh(u')` at every point. -/
theorem stabValue_add (H : Subgroup (Gamma ρ)) [Finite (Gamma ρ ⧸ H)]
    (hH : IsOpen (H : Set (Gamma ρ))) (hHG : ∀ g : tateImage ρ, SemidirectProduct.inr g ∈ H)
    (m : ℕ) (u u' : (levelEdgeCoeffs p s χ H m hρ hχ hH).V) (σ : Gal(Ω F/F))
    (hσ : σ ∈ geomPreimage K F p (geomStab s H)) :
    stabValue s χ hD hρ hχ H hH hHG m (u + u') σ hσ =
      stabValue s χ hD hρ hχ H hH hHG m u σ hσ + stabValue s χ hD hρ hχ H hH hHG m u' σ hσ := by
  simp only [stabValue, map_add]
  rfl

/-- `Sh` is additive: `Sh(-u) = -Sh(u)` at every point. -/
theorem stabValue_neg (H : Subgroup (Gamma ρ)) [Finite (Gamma ρ ⧸ H)]
    (hH : IsOpen (H : Set (Gamma ρ))) (hHG : ∀ g : tateImage ρ, SemidirectProduct.inr g ∈ H)
    (m : ℕ) (u : (levelEdgeCoeffs p s χ H m hρ hχ hH).V) (σ : Gal(Ω F/F))
    (hσ : σ ∈ geomPreimage K F p (geomStab s H)) :
    stabValue s χ hD hρ hχ H hH hHG m (-u) σ hσ = -stabValue s χ hD hρ hχ H hH hHG m u σ hσ := by
  simp only [stabValue, map_neg]
  rfl

/-- `Sh(0) = 0` at every point. -/
theorem stabValue_zero (H : Subgroup (Gamma ρ)) [Finite (Gamma ρ ⧸ H)]
    (hH : IsOpen (H : Set (Gamma ρ))) (hHG : ∀ g : tateImage ρ, SemidirectProduct.inr g ∈ H)
    (m : ℕ) (σ : Gal(Ω F/F)) (hσ : σ ∈ geomPreimage K F p (geomStab s H)) :
    stabValue s χ hD hρ hχ H hH hHG m 0 σ hσ = 0 := by
  simp only [stabValue, map_zero]
  rfl

end Shapiro

section Translation

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  (p : ℕ) [Fact p.Prime] (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ) (n m : ℕ)
  [Finite (Gamma ρ ⧸ gammaLevel ρ (p ^ n))] (hρ : Continuous ρ) (hχ : Continuous χ)
  (hq : IsOpen (gammaLevel ρ (p ^ n) : Set (Gamma ρ)))

/-- **Translation on `V_{n,m}` is additive in `x ∈ ℤ[T_n]`** (`levelDeckV`): on cocycles it is
the coefficient map of `levelDeckHom x`, which is additive in `x`. -/
theorem levelDeckV_add (x y : MonoidAlgebra ℤ (TLevel D (p ^ n))) :
    levelDeckV p s χ n m hρ hχ hq (x + y) =
      levelDeckV p s χ n m hρ hχ hq x + levelDeckV p s χ n m hρ hχ hq y := by
  have := LevelMod.continuousSMul p s χ (gammaLevel ρ (p ^ n)) m hρ hχ hq
  refine AddMonoidHom.ext fun v ↦ ?_
  rw [AddMonoidHom.add_apply]
  change ContCohomology.H1 (geomKernel ρ) (LevelMod p s χ (gammaLevel ρ (p ^ n)) m) at v
  induction v using QuotientAddGroup.induction_on with
  | H c =>
    change ContCohomology.explicitCoeff1 (geomKernel ρ) (LevelMod p s χ (gammaLevel ρ (p ^ n)) m)
        (levelDeckHom p s χ n m (x + y)) continuous_of_discreteTopology
          (c : ContCohomology.H1 (geomKernel ρ) (LevelMod p s χ (gammaLevel ρ (p ^ n)) m)) =
      ContCohomology.explicitCoeff1 (geomKernel ρ) (LevelMod p s χ (gammaLevel ρ (p ^ n)) m)
        (levelDeckHom p s χ n m x) continuous_of_discreteTopology
          (c : ContCohomology.H1 (geomKernel ρ) (LevelMod p s χ (gammaLevel ρ (p ^ n)) m)) +
      ContCohomology.explicitCoeff1 (geomKernel ρ) (LevelMod p s χ (gammaLevel ρ (p ^ n)) m)
        (levelDeckHom p s χ n m y) continuous_of_discreteTopology
          (c : ContCohomology.H1 (geomKernel ρ) (LevelMod p s χ (gammaLevel ρ (p ^ n)) m))
    rw [ContCohomology.explicitCoeff1_mk, ContCohomology.explicitCoeff1_mk,
      ContCohomology.explicitCoeff1_mk, ← QuotientAddGroup.mk_add]
    congr 1
    refine Subtype.ext (funext fun g ↦ ?_)
    change LevelMod.mk p s χ _ m (levelRingAct ρ (ZMod (p ^ m)) (ZMod (p ^ m)) (p ^ n) (x + y)
      (LevelMod.toFun p s χ _ m _)) = LevelMod.mk p s χ _ m (levelRingAct ρ (ZMod (p ^ m))
        (ZMod (p ^ m)) (p ^ n) x (LevelMod.toFun p s χ _ m _)) + LevelMod.mk p s χ _ m
        (levelRingAct ρ (ZMod (p ^ m)) (ZMod (p ^ m)) (p ^ n) y (LevelMod.toFun p s χ _ m _))
    rw [map_add, LinearMap.add_apply]
    rfl

/-- **Translation on `V_{n,m}` by `0 ∈ ℤ[T_n]` is `0`** (`levelDeckV`). -/
theorem levelDeckV_zero : levelDeckV p s χ n m hρ hχ hq 0 = 0 :=
  (AddMonoidHom.mk' (levelDeckV p s χ n m hρ hχ hq) (levelDeckV_add p s χ n m hρ hχ hq)).map_zero

/-- **Translation on `V_{n,m}` is `ℤ`-linear in `x ∈ ℤ[T_n]`** (`levelDeckV`). -/
theorem levelDeckV_zsmul (b : ℤ) (x : MonoidAlgebra ℤ (TLevel D (p ^ n))) :
    levelDeckV p s χ n m hρ hχ hq (b • x) = b • levelDeckV p s χ n m hρ hχ hq x :=
  map_zsmul (AddMonoidHom.mk' (levelDeckV p s χ n m hρ hχ hq)
    (levelDeckV_add p s χ n m hρ hχ hq)) b x

end Translation

namespace AbelianVariety

variable {K : Type} [Field K]

open scoped CategoryTheory.MonObj TauCeti.AlgebraicGeometry.AbelianVariety.Hom

/-- The point map of a product `f * g` of homomorphisms (the pointwise group law) is the sum. -/
private theorem pointHom_mul_aux {A B : AbelianVariety K} (f g : A ⟶ B) (R : Type) [CommRing R]
    [Algebra K R] : pointHom (f * g) R = pointHom f R + pointHom g R := by
  ext P
  change Additive.toMul P ≫ Hom.toOverHom (f * g) =
    (Additive.toMul P ≫ Hom.toOverHom f) * (Additive.toMul P ≫ Hom.toOverHom g)
  rw [Hom.toOverHom_mul]
  exact MonObj.comp_mul (M := B.toOver) _ _ _

/-- The point map of the identity element `1 : A ⟶ B` of the group of homomorphisms is `0`. -/
private theorem pointHom_one_aux {A B : AbelianVariety K} (R : Type) [CommRing R]
    [Algebra K R] : pointHom (1 : A ⟶ B) R = 0 := by
  ext P
  change Additive.toMul P ≫ Hom.toOverHom (1 : A ⟶ B) = 1
  rw [Hom.toOverHom_one]
  exact MonObj.comp_one (M := B.toOver) _

/-- `endPointHom` turns the sum in `End(A_{K̄})`, the pointwise group law, into the sum of point
maps. -/
theorem endPointHom_toHom_add (A : AbelianVariety K)
    (x y : AbelianVariety.End (A.baseChange (k̄ K))) :
    endPointHom A (End.toHom (x + y)) =
      endPointHom A (End.toHom x) + endPointHom A (End.toHom y) := by
  ext P
  obtain ⟨Q, rfl⟩ := (AV.baseChangePointEquiv (k := k̄ K) (ofTC A) (k̄ K)).surjective P
  change AV.baseChangePointEquiv (k := k̄ K) (ofTC A) (k̄ K) (pointHom (End.toHom (x + y)) (k̄ K)
      ((AV.baseChangePointEquiv (k := k̄ K) (ofTC A) (k̄ K)).symm
        (AV.baseChangePointEquiv (k := k̄ K) (ofTC A) (k̄ K) Q))) =
    AV.baseChangePointEquiv (k := k̄ K) (ofTC A) (k̄ K) (pointHom (End.toHom x) (k̄ K)
      ((AV.baseChangePointEquiv (k := k̄ K) (ofTC A) (k̄ K)).symm
        (AV.baseChangePointEquiv (k := k̄ K) (ofTC A) (k̄ K) Q))) +
    AV.baseChangePointEquiv (k := k̄ K) (ofTC A) (k̄ K) (pointHom (End.toHom y) (k̄ K)
      ((AV.baseChangePointEquiv (k := k̄ K) (ofTC A) (k̄ K)).symm
        (AV.baseChangePointEquiv (k := k̄ K) (ofTC A) (k̄ K) Q)))
  rw [AddEquiv.symm_apply_apply, End.toHom_add, pointHom_mul_aux]
  exact map_add (AV.baseChangePointEquiv (k := k̄ K) (ofTC A) (k̄ K)) _ _

/-- `endPointHom` of `0 ∈ End(A_{K̄})`, the constant homomorphism, is `0`. -/
theorem endPointHom_toHom_zero (A : AbelianVariety K) :
    endPointHom A (End.toHom (0 : AbelianVariety.End (A.baseChange (k̄ K)))) = 0 := by
  ext P
  obtain ⟨Q, rfl⟩ := (AV.baseChangePointEquiv (k := k̄ K) (ofTC A) (k̄ K)).surjective P
  change AV.baseChangePointEquiv (k := k̄ K) (ofTC A) (k̄ K) (pointHom (End.toHom 0) (k̄ K)
      ((AV.baseChangePointEquiv (k := k̄ K) (ofTC A) (k̄ K)).symm
        (AV.baseChangePointEquiv (k := k̄ K) (ofTC A) (k̄ K) Q))) = 0
  rw [AddEquiv.symm_apply_apply, End.toHom_zero, pointHom_one_aux]
  exact map_zero (AV.baseChangePointEquiv (k := k̄ K) (ofTC A) (k̄ K))

/-- `endPointHom` turns integer multiples in `End(A_{K̄})` into integer multiples of point maps
(`endPointHom_toHom_add`). -/
theorem endPointHom_toHom_zsmul (A : AbelianVariety K) (b : ℤ)
    (x : AbelianVariety.End (A.baseChange (k̄ K))) :
    endPointHom A (End.toHom (b • x)) = b • endPointHom A (End.toHom x) :=
  map_zsmul (AddMonoidHom.mk' (fun x : AbelianVariety.End (A.baseChange (k̄ K)) ↦
    endPointHom A (End.toHom x)) (endPointHom_toHom_add A)) b x

end AbelianVariety

section DeckLevel

variable {K F : Type} [Field K] [Field F] [Algebra K F]
  {f : GK K F → Pi1 K F} {p : ℕ} [Fact p.Prime] (𝒞 : CoverTower f p)

/-- **`θ_n` is the deck action of `Δ/Δ_n`** (draft §5, splitglobal.tex l.9–12: the covers `C_n`
have geometric deck group `J_X[p^n]`). Every `σ ∈ Gal(Ω/K̄ · F)` moves the generic point
`Spec Ω → C_{n,K̄}` (through `F_n ⊆ Ω`, and `K̄ ≅ K̄ ⊆ Ω` along `ι`) by the deck transformation
`τ_n(θ_n(σ mod Δ_n))`. This determines `θ_n`: by `CoverTower.exists_τ_of_comp_π_eq` the point
`σ y` is `τ_n(t) y` for some `t`, which is unique since `φ_n(τ_n(t) y) = φ_n(y) + t`. -/
def CoverTower.IsDeckLevel (ι : Kbar K F ≃ₐ[K] k̄ K) (n : ℕ)
    (θ : TLevel (GeomProP K F p) (p ^ n) ≃* 𝒞.Deck n) : Prop :=
  ∀ σ : (res K F).ker,
    baseChangePoint ((Kbar K F).val.comp ι.symm.toAlgHom)
        (SAV.specMap (((σ : Gal(Ω F/F)).restrictScalars K).toAlgHom) ≫
          SAV.specMap ((coverField f p n).val.restrictScalars K) ≫ 𝒞.ηC n) =
      baseChangePoint ((Kbar K F).val.comp ι.symm.toAlgHom)
          (SAV.specMap ((coverField f p n).val.restrictScalars K) ≫ 𝒞.ηC n) ≫
        (𝒞.τ n (θ ((project K F p σ : GeomTate K F p) :
          TLevel (GeomProP K F p) (p ^ n)))).hom.left

variable [CharZero K] [CharZero F]

/-- **The identification `T = Δ^ab ≅ T_pJ_X`, normalised by the deck action** (draft §5,
splitglobal.tex l.9–12: "It chooses covers `C_n` with geometric deck group `J_X[p^n]`"; S. Lang,
*Abelian varieties*, Interscience, 1959, Chapter VI, Theorem 3; J.-P. Serre, *Algebraic groups and
class fields*, Springer, 1988, Chapter VI, Proposition 9). There are `θT : Δ^ab ≅ T_pJ_X` and its
reductions `θ n : T/p^n ≅ J_X[p^n]` such that `Δ/Δ_n` acts on the generic point of `C_{n,K̄}`
through `θ n` and `CoverTower.τ` (`CoverTower.IsDeckLevel`).

Proof sketch. For `σ ∈ Gal(Ω/K̄ · F)` the points `σ y` and `y` of `C_{n,K̄}` lie over the same
point of `X`, so `σ y = τ_n(t) y` for a unique `t` (`CoverTower.exists_τ_of_comp_π_eq`, and
`φ_n ∘ τ_n(t) = φ_n + t`). So `t = σ Q_n - Q_n` with `Q_n = φ_n(y)`: the Kummer map of
`AJ_{x₀}(η_X) = p^n Q_n`. It depends only on `σ mod Δ_n`, since `Gal(Ω/K̄ · F_n)` is the preimage
of `Δ_n` (`fixingSubgroup_base_sup_coverField`); it is a homomorphism, injective, and onto as
`|Δ/Δ_n| = |J_X[p^n]|`. As `p Q_{n+1} - Q_n ∈ J_X[p^n](K̄)` is fixed by `σ`, the `θ_n` are
compatible, and `θT` is their inverse limit. (`Standard.exists_geometricAbelianization_tateModule`
gives some `Δ^ab ≅ T_pJ_X`, but `exists_deckData_isGlobalKummerPair` needs this one: the deck
compatibility determines `θ_n` up to sign.)

Proof: from `CoverTower.exists_levelEquiv_deck`, `CoverTower.tateModuleTransition_deck` and
`exists_addEquiv_tateModule_of_levelEquiv`. -/
theorem CoverTower.exists_isDeckLevel (hF : IsCurveFunctionField K F) (hcont : Continuous f)
    (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h n, f (g * h) * (f g * f h)⁻¹ ∈ abelianLevel K F p n)
    (ι : Kbar K F ≃ₐ[K] k̄ K) :
    ∃ (θT : Additive (TopologicalAbelianization (GeomProP K F p)) ≃+ 𝒞.T)
      (θ : ∀ n : ℕ, TLevel (GeomProP K F p) (p ^ n) ≃* 𝒞.Deck n),
      (∀ (n : ℕ) (t : TopologicalAbelianization (GeomProP K F p)),
        θ n (t : TLevel (GeomProP K F p) (p ^ n)) =
          Multiplicative.ofAdd (TateModule.proj n (θT (Additive.ofMul t)))) ∧
      ∀ n, 𝒞.IsDeckLevel ι n (θ n) := by
  choose θ hθ using fun n ↦ 𝒞.exists_levelEquiv_deck hF hcont hres hab ι n
  have hproj : Function.Surjective fun σ : (res K F).ker ↦ (project K F p σ : GeomTate K F p) :=
    (QuotientGroup.mk'_surjective _).comp (project_surjective K F p)
  obtain ⟨θT, hθT⟩ := exists_addEquiv_tateModule_of_levelEquiv hF θ fun n t ↦ by
    obtain ⟨σ, rfl⟩ := hproj t
    exact 𝒞.tateModuleTransition_deck ((Kbar K F).val.comp ι.symm.toAlgHom) σ
      (comp_val_comp_eq_of_mem_ker_res σ ι.symm.toAlgHom) (hθ n σ) (hθ (n + 1) σ)
  exact ⟨θT, θ, hθT, hθ⟩

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ρ : G →* ContinuousOut (GeomProP K F p)} (s : AbelianSplitting ρ)

variable {𝒞} in
-- The statement keeps `[CharZero F]` and `[IsTopologicalGroup G]` of its section, although the
-- proof does not use them.
set_option linter.unusedSectionVars false in
/-- **The deck identification is equivariant** (draft §5, splitglobal.tex l.151–152: "The
induced arithmetic action is that of the pointed cover"). If `θ_n : T/p^n ≅ J_X[p^n]` is the
action of `Δ/Δ_n` on the generic point of `C_{n,K̄}` (`CoverTower.IsDeckLevel`), then it is
equivariant for `π₁(X)`, acting on `T/p^n` through `r = toDescended` and on `J_X[p^n]` through
`G_K` and `ι`.

Proof sketch. For `y ∈ π₁(X)` with lift `γ ∈ Gal(Ω/F)`, `y` acts on `T/p^n` by
`σ ↦ γ σ γ⁻¹` (`project_conj`, `proj_toDescended` and `hπ`). Now `γ σ γ⁻¹` moves the generic point
by the Galois conjugate `γ τ_n(θ_n σ) γ⁻¹ = τ_n(γ θ_n(σ))` (`CoverTower.galoisConjAut_τ`), so
`θ_n(γ σ γ⁻¹) = γ θ_n(σ)` by uniqueness. Equivalently, `θ_n(σ) = σ Q_n - Q_n` with
`γ⁻¹ Q_n - Q_n ∈ J_X(K̄)` (`p^n Q_n = AJ_{x₀}(η_X)`), so `γ σ γ⁻¹ Q_n - Q_n = γ (σ Q_n - Q_n)`.

Proof: from `project_conj`, `CoverTower.baseChangePoint_specMap_conj` and
`CoverTower.eq_of_baseChangePoint_comp_τ`. -/
theorem CoverTower.IsDeckLevel.apply_levelAut (hF : IsCurveFunctionField K F)
    (hcont : Continuous f) (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h n, f (g * h) * (f g * f h)⁻¹ ∈ abelianLevel K F p n)
    (π : GK K F →* G) (hπ : ρ.comp (π.comp (pi1Res K F)) = outerPi1 K F p)
    {ι : Kbar K F ≃ₐ[K] k̄ K} {n : ℕ} {θ : TLevel (GeomProP K F p) (p ^ n) ≃* 𝒞.Deck n}
    (hθ : 𝒞.IsDeckLevel ι n θ) (y : Pi1 K F) (t : TLevel (GeomProP K F p) (p ^ n)) :
    θ (levelAut ρ (p ^ n) (AbelianSplitting.toGammaHom ρ s
        (toDescended ρ (π.comp (pi1Res K F)) hπ y)).right t) =
      Multiplicative.ofAdd (TateModule.levelMap ((ofTC 𝒞.𝒥X.J).map
        (ι.autCongr (pi1Res K F y)).toAlgHom) n (Multiplicative.toAdd (θ t))) := by
  obtain ⟨δ, rfl⟩ := QuotientGroup.mk_surjective y
  obtain ⟨σ, rfl⟩ : ∃ σ : (res K F).ker,
      ((project K F p σ : GeomTate K F p) : TLevel (GeomProP K F p) (p ^ n)) = t := by
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective t
    obtain ⟨d, rfl⟩ := QuotientGroup.mk_surjective u
    obtain ⟨σ, rfl⟩ := project_surjective K F p d
    exact ⟨σ, rfl⟩
  -- `y` acts on `T/p^n` through conjugation by its lift `δ`.
  have hL : levelAut ρ (p ^ n) (AbelianSplitting.toGammaHom ρ s
      (toDescended ρ (π.comp (pi1Res K F)) hπ (δ : Pi1 K F))).right
        ((project K F p σ : GeomTate K F p) : TLevel (GeomProP K F p) (p ^ n)) =
      ((project K F p (MulAut.conjNormal δ σ) : GeomTate K F p) :
        TLevel (GeomProP K F p) (p ^ n)) := by
    have hR : (s.toHom (toDescended ρ (π.comp (pi1Res K F)) hπ (δ : Pi1 K F))).right =
        π (pi1Res K F (δ : Pi1 K F)) :=
      DFunLike.congr_fun s.rightHom_comp _
    rw [levelAut_mk, project_conj]
    congr 1
    change outerAb _ (ρ (s.toHom (toDescended ρ (π.comp (pi1Res K F)) hπ (δ : Pi1 K F))).right)
      _ = _
    rw [hR, show ρ (π (pi1Res K F (δ : Pi1 K F))) = outerPi1 K F p (δ : Pi1 K F) from
      DFunLike.congr_fun hπ (δ : Pi1 K F)]
    exact outerAb_mk_apply _ _
  rw [hL]
  set κ : k̄ K →ₐ[K] Ω F := (Kbar K F).val.comp ι.symm.toAlgHom
  set y₀ := SAV.specMap ((coverField f p n).val.restrictScalars K) ≫ 𝒞.ηC n
  have hδ : (δ.restrictScalars K).toAlgHom.comp κ =
      κ.comp (ι.autCongr (res K F δ)).toAlgHom := by
    ext c
    change δ ((ι.symm c : Kbar K F) : Ω F) =
      ((ι.symm (ι (res K F δ (ι.symm c))) : Kbar K F) : Ω F)
    rw [AlgEquiv.symm_apply_apply, res_apply_coe]
  have hσ : ((σ : Gal(Ω F/F)).restrictScalars K).toAlgHom.comp κ = κ := by
    ext c
    change (σ : Gal(Ω F/F)) ((ι.symm c : Kbar K F) : Ω F) = ((ι.symm c : Kbar K F) : Ω F)
    rw [← res_apply_coe, MonoidHom.mem_ker.mp σ.2]
    rfl
  -- `δ⁻¹` fixes `F`, so `δ⁻¹ y₀` and `y₀` lie over the generic point of `X`.
  have hy : SAV.specMap (δ.restrictScalars K)⁻¹.toAlgHom ≫ y₀ ≫ 𝒞.π n = y₀ ≫ 𝒞.π n := by
    have hj : ((δ.restrictScalars K)⁻¹.toAlgHom.comp
        ((coverField f p n).val.restrictScalars K)).comp
          (IsScalarTower.toAlgHom K F (coverField f p n)) =
        ((coverField f p n).val.restrictScalars K).comp
          (IsScalarTower.toAlgHom K F (coverField f p n)) := by
      ext x
      exact δ⁻¹.commutes x
    simp only [y₀, Category.assoc, 𝒞.ηC_π n]
    rw [← Category.assoc, ← Category.assoc, ← SAV.specMap_comp, ← SAV.specMap_comp, hj,
      SAV.specMap_comp, Category.assoc]
  refine 𝒞.eq_of_baseChangePoint_comp_τ κ y₀ ((hθ (MulAut.conjNormal δ σ)).symm.trans ?_)
  exact 𝒞.baseChangePoint_specMap_conj hF hcont hres hab n κ hδ hσ y₀ hy (hθ σ)

end DeckLevel

section Global

variable {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero K] [CharZero F]
  {f : GK K F → Pi1 K F} {p : ℕ} [Fact p.Prime] (𝒞 : CoverTower f p)
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ρ : G →* ContinuousOut (GeomProP K F p)} (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ)
  [∀ n : ℕ, Finite (Gamma ρ ⧸ gammaLevel ρ (p ^ n))]

/-- **Global Kummer pairs add**: for `(v, x)` with witness `(a, D)` and `(v', x')` with witness
`(a', D')`, `(v + v', x + x')` is a pair with witness `(a a', D + D')`. The `p^m`-th roots of
`a a'` are `α α' ξ` with `ξ^{p^m} = 1`, and `Gal(Ω/K̄ · F_n)` fixes `ξ ∈ K̄`. -/
theorem IsGlobalKummerPair.add (hD : IsTopologicallyFinitelyGenerated (GeomProP K F p))
    (hρ : Continuous ρ) (hχ : Continuous χ) (ι : Kbar K F ≃ₐ[K] k̄ K)
    (hE : ∀ n, IsCurveFunctionField K (coverField f p n)) {ζ : ℕ → Ω F} {n m : ℕ}
    (hq : IsOpen (gammaLevel ρ (p ^ n) : Set (Gamma ρ))) (hζ : ζ m ^ p ^ m = 1)
    {v v' : (levelEdgeCoeffs p s χ (gammaLevel ρ (p ^ n)) m hρ hχ hq).V}
    {x x' : TateModuleLevel p ((ofTC (𝒞.𝒥 n).J).Point (k̄ K)) m}
    (h : IsGlobalKummerPair 𝒞 s χ hD hρ hχ ι hE ζ n m hq v x)
    (h' : IsGlobalKummerPair 𝒞 s χ hD hρ hχ ι hE ζ n m hq v' x') :
    IsGlobalKummerPair 𝒞 s χ hD hρ hχ ι hE ζ n m hq (v + v') (x + x') := by
  obtain ⟨a, D, hD₁, hD₂, hD₃⟩ := h
  obtain ⟨a', D', hD₁', hD₂', hD₃'⟩ := h'
  refine ⟨a * a', D + D', ?_, ?_, ?_⟩
  · rw [TauCeti.Divisor.principal_mul, ← hD₁, ← hD₁', smul_add]
  · rw [map_add, map_add, hD₂, hD₂', AddSubgroup.coe_add]
  · intro γ hγ σ hσ
    have hp : 0 < p ^ m := pow_pos (Fact.out : p.Prime).pos m
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq ((a : coverGeomField f p n) : Ω F) hp
    obtain ⟨α', hα'⟩ := IsAlgClosed.exists_pow_nat_eq ((a' : coverGeomField f p n) : Ω F) hp
    have ha : ((a : coverGeomField f p n) : Ω F) ≠ 0 := by simp
    have ha' : ((a' : coverGeomField f p n) : Ω F) ≠ 0 := by simp
    have hα0 : α ≠ 0 := fun h0 ↦ ha (by rw [← hα, h0, zero_pow hp.ne'])
    have hα0' : α' ≠ 0 := fun h0 ↦ ha' (by rw [← hα', h0, zero_pow hp.ne'])
    have hγ' : γ ^ p ^ m =
        ((a : coverGeomField f p n) : Ω F) * ((a' : coverGeomField f p n) : Ω F) := by
      rw [hγ]
      simp
    have hξ : (γ / (α * α')) ^ p ^ m = 1 := by
      rw [div_pow, mul_pow, hα, hα', hγ', div_self (mul_ne_zero ha ha')]
    have hσξ := apply_eq_of_mem_ker_res_of_pow_eq_one (geomPreimage_le_ker_res _ hσ) hp hξ
    have hγα : γ = α * α' * (γ / (α * α')) := by
      rw [mul_div_cancel₀ _ (mul_ne_zero hα0 hα0')]
    rw [hγα, map_mul, map_mul, hD₃ α hα σ hσ, hD₃' α' hα' σ hσ, hσξ, stabValue_add,
      ZMod.val_add, ← pow_eq_pow_mod _ hζ, pow_add]
    ring

/-- **The zero pair**: `(0, 0)` is a global Kummer pair, with witness `(1, 0)`: the `p^m`-th roots
of `1` lie in `K̄`, so `Gal(Ω/K̄ · F_n)` fixes them. -/
theorem IsGlobalKummerPair.zero (hD : IsTopologicallyFinitelyGenerated (GeomProP K F p))
    (hρ : Continuous ρ) (hχ : Continuous χ) (ι : Kbar K F ≃ₐ[K] k̄ K)
    (hE : ∀ n, IsCurveFunctionField K (coverField f p n)) {ζ : ℕ → Ω F} {n m : ℕ}
    (hq : IsOpen (gammaLevel ρ (p ^ n) : Set (Gamma ρ))) :
    IsGlobalKummerPair 𝒞 s χ hD hρ hχ ι hE ζ n m hq 0 0 := by
  refine ⟨1, 0, ?_, ?_, ?_⟩
  · rw [smul_zero, TauCeti.Divisor.principal_one]
  · rw [map_zero, map_zero]
    rfl
  · intro α hα σ hσ
    have hp : 0 < p ^ m := pow_pos (Fact.out : p.Prime).pos m
    have hα1 : α ^ p ^ m = 1 := by
      rw [hα]
      simp
    rw [apply_eq_of_mem_ker_res_of_pow_eq_one (geomPreimage_le_ker_res _ hσ) hp hα1,
      stabValue_zero, ZMod.val_zero, pow_zero, one_mul]

/-- **Global Kummer pairs negate**: if `(v, x)` is a pair with witness `(a, D)`, then `(-v, -x)`
is a pair with witness `(a⁻¹, -D)`: the `p^m`-th roots of `a⁻¹` are the inverses of those of
`a`. -/
theorem IsGlobalKummerPair.neg (hD : IsTopologicallyFinitelyGenerated (GeomProP K F p))
    (hρ : Continuous ρ) (hχ : Continuous χ) (ι : Kbar K F ≃ₐ[K] k̄ K)
    (hE : ∀ n, IsCurveFunctionField K (coverField f p n)) {ζ : ℕ → Ω F} {n m : ℕ}
    (hq : IsOpen (gammaLevel ρ (p ^ n) : Set (Gamma ρ))) (hζ : ζ m ^ p ^ m = 1)
    {v : (levelEdgeCoeffs p s χ (gammaLevel ρ (p ^ n)) m hρ hχ hq).V}
    {x : TateModuleLevel p ((ofTC (𝒞.𝒥 n).J).Point (k̄ K)) m}
    (h : IsGlobalKummerPair 𝒞 s χ hD hρ hχ ι hE ζ n m hq v x) :
    IsGlobalKummerPair 𝒞 s χ hD hρ hχ ι hE ζ n m hq (-v) (-x) := by
  obtain ⟨a, D, hD₁, hD₂, hD₃⟩ := h
  refine ⟨a⁻¹, -D, ?_, ?_, ?_⟩
  · rw [smul_neg, hD₁, TauCeti.Divisor.principal_inv]
  · rw [map_neg, map_neg, hD₂, AddSubgroup.coe_neg]
  · intro β hβ σ hσ
    have hp : 0 < p ^ m := pow_pos (Fact.out : p.Prime).pos m
    have : NeZero (p ^ m) := ⟨hp.ne'⟩
    have hβ' : β⁻¹ ^ p ^ m = ((a : coverGeomField f p n) : Ω F) := by
      rw [inv_pow, hβ]
      simp
    have h1 := hD₃ β⁻¹ hβ' σ hσ
    rw [stabValue_neg]
    set k := stabValue s χ hD hρ hχ _ hq (inr_mem_gammaLevel n) m v σ hσ
    have hk : ζ m ^ (-k).val * ζ m ^ k.val = 1 := by
      rw [← pow_add, pow_eq_pow_mod _ hζ, ← ZMod.val_add, neg_add_cancel, ZMod.val_zero,
        pow_zero]
    have h2 : σ β = (ζ m ^ k.val * β⁻¹)⁻¹ := by
      rw [← h1, map_inv₀, inv_inv]
    rw [h2, mul_inv_rev, inv_inv, ← eq_inv_of_mul_eq_one_left hk, mul_comm]

/-- **Integer multiples of global Kummer pairs**: if `(v, x)` is a pair, so is `(b v, b x)` for
every `b ∈ ℤ` (`IsGlobalKummerPair.zero`, `IsGlobalKummerPair.add`, `IsGlobalKummerPair.neg`). -/
theorem IsGlobalKummerPair.zsmul (hD : IsTopologicallyFinitelyGenerated (GeomProP K F p))
    (hρ : Continuous ρ) (hχ : Continuous χ) (ι : Kbar K F ≃ₐ[K] k̄ K)
    (hE : ∀ n, IsCurveFunctionField K (coverField f p n)) {ζ : ℕ → Ω F} {n m : ℕ}
    (hq : IsOpen (gammaLevel ρ (p ^ n) : Set (Gamma ρ))) (hζ : ζ m ^ p ^ m = 1)
    {v : (levelEdgeCoeffs p s χ (gammaLevel ρ (p ^ n)) m hρ hχ hq).V}
    {x : TateModuleLevel p ((ofTC (𝒞.𝒥 n).J).Point (k̄ K)) m}
    (h : IsGlobalKummerPair 𝒞 s χ hD hρ hχ ι hE ζ n m hq v x) (b : ℤ) :
    IsGlobalKummerPair 𝒞 s χ hD hρ hχ ι hE ζ n m hq (b • v) (b • x) := by
  induction b using Int.induction_on with
  | zero =>
    rw [zero_smul, zero_smul]
    exact IsGlobalKummerPair.zero 𝒞 s χ hD hρ hχ ι hE hq
  | succ i ih =>
    rw [add_smul, add_smul, one_smul, one_smul]
    exact IsGlobalKummerPair.add 𝒞 s χ hD hρ hχ ι hE hq hζ ih h
  | pred i ih =>
    rw [sub_smul, sub_smul, one_smul, one_smul, sub_eq_add_neg, sub_eq_add_neg]
    exact IsGlobalKummerPair.add 𝒞 s χ hD hρ hχ ι hE hq hζ ih
      (IsGlobalKummerPair.neg 𝒞 s χ hD hρ hχ ι hE hq hζ h)

/-- **The deck compatibility extends linearly** from the translations to the group ring: if,
for a homomorphism `E : T/p^n → End(J_{n,K̄})`, translation by every `t ∈ T/p^n` (`single t 1`)
sends Kummer pairs `(v, w)` to Kummer pairs `(t v, E(t) w)`, then every `x ∈ ℤ[T/p^n]` sends
them to Kummer pairs `(x v, E(x) w)`. Both sides are additive in `x` (`levelDeckV_add`,
`AbelianVariety.endPointHom_toHom_add`), and pairs form a subgroup (`IsGlobalKummerPair.zsmul`,
`IsGlobalKummerPair.add`). -/
theorem IsGlobalKummerPair.levelDeckV_of_single
    (hD : IsTopologicallyFinitelyGenerated (GeomProP K F p)) (hρ : Continuous ρ)
    (hχ : Continuous χ) (ι : Kbar K F ≃ₐ[K] k̄ K)
    (hE : ∀ n, IsCurveFunctionField K (coverField f p n)) {ζ : ℕ → Ω F} {n m : ℕ}
    (hq : IsOpen (gammaLevel ρ (p ^ n) : Set (Gamma ρ))) (hζ : ζ m ^ p ^ m = 1)
    (E : TLevel (GeomProP K F p) (p ^ n) →* AbelianVariety.End ((𝒞.𝒥 n).J.baseChange (k̄ K)))
    (h : ∀ (t : TLevel (GeomProP K F p) (p ^ n))
      (v : (levelEdgeCoeffs p s χ (gammaLevel ρ (p ^ n)) m hρ hχ hq).V)
      (w : TateModuleLevel p ((ofTC (𝒞.𝒥 n).J).Point (k̄ K)) m),
      IsGlobalKummerPair 𝒞 s χ hD hρ hχ ι hE ζ n m hq v w →
      IsGlobalKummerPair 𝒞 s χ hD hρ hχ ι hE ζ n m hq
        (levelDeckV p s χ n m hρ hχ hq (MonoidAlgebra.single t 1) v)
        (TateModule.levelMap (AbelianVariety.endPointHom (𝒞.𝒥 n).J (End.toHom (E t))) m w))
    (x : MonoidAlgebra ℤ (TLevel (GeomProP K F p) (p ^ n)))
    {v : (levelEdgeCoeffs p s χ (gammaLevel ρ (p ^ n)) m hρ hχ hq).V}
    {w : TateModuleLevel p ((ofTC (𝒞.𝒥 n).J).Point (k̄ K)) m}
    (hvw : IsGlobalKummerPair 𝒞 s χ hD hρ hχ ι hE ζ n m hq v w) :
    IsGlobalKummerPair 𝒞 s χ hD hρ hχ ι hE ζ n m hq (levelDeckV p s χ n m hρ hχ hq x v)
      (TateModule.levelMap (AbelianVariety.endPointHom (𝒞.𝒥 n).J
        (End.toHom (MonoidAlgebra.lift ℤ (AbelianVariety.End ((𝒞.𝒥 n).J.baseChange (k̄ K)))
          (TLevel (GeomProP K F p) (p ^ n)) E x))) m w) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero =>
    have hw : TateModule.levelMap (AbelianVariety.endPointHom (𝒞.𝒥 n).J
        (End.toHom (MonoidAlgebra.lift ℤ (AbelianVariety.End ((𝒞.𝒥 n).J.baseChange (k̄ K)))
          (TLevel (GeomProP K F p) (p ^ n)) E 0))) m w = 0 := by
      rw [map_zero, AbelianVariety.endPointHom_toHom_zero]
      exact Subtype.ext (TateModule.levelMap_apply _ m w)
    rw [levelDeckV_zero, AddMonoidHom.zero_apply, hw]
    exact IsGlobalKummerPair.zero 𝒞 s χ hD hρ hχ ι hE hq
  | add x y hx hy =>
    have hw : TateModule.levelMap (AbelianVariety.endPointHom (𝒞.𝒥 n).J
        (End.toHom (MonoidAlgebra.lift ℤ (AbelianVariety.End ((𝒞.𝒥 n).J.baseChange (k̄ K)))
          (TLevel (GeomProP K F p) (p ^ n)) E (x + y)))) m w =
        TateModule.levelMap (AbelianVariety.endPointHom (𝒞.𝒥 n).J
          (End.toHom (MonoidAlgebra.lift ℤ (AbelianVariety.End ((𝒞.𝒥 n).J.baseChange (k̄ K)))
            (TLevel (GeomProP K F p) (p ^ n)) E x))) m w +
        TateModule.levelMap (AbelianVariety.endPointHom (𝒞.𝒥 n).J
          (End.toHom (MonoidAlgebra.lift ℤ (AbelianVariety.End ((𝒞.𝒥 n).J.baseChange (k̄ K)))
            (TLevel (GeomProP K F p) (p ^ n)) E y))) m w := by
      rw [map_add, AbelianVariety.endPointHom_toHom_add]
      exact Subtype.ext (TateModule.levelMap_apply _ m w)
    rw [levelDeckV_add, AddMonoidHom.add_apply, hw]
    exact IsGlobalKummerPair.add 𝒞 s χ hD hρ hχ ι hE hq hζ hx hy
  | single t b =>
    have hv : levelDeckV p s χ n m hρ hχ hq (MonoidAlgebra.single t b) v =
        b • levelDeckV p s χ n m hρ hχ hq (MonoidAlgebra.single t 1) v := by
      rw [← AddMonoidHom.smul_apply, ← levelDeckV_zsmul, MonoidAlgebra.smul_single', mul_one]
    have hw : TateModule.levelMap (AbelianVariety.endPointHom (𝒞.𝒥 n).J
        (End.toHom (MonoidAlgebra.lift ℤ (AbelianVariety.End ((𝒞.𝒥 n).J.baseChange (k̄ K)))
          (TLevel (GeomProP K F p) (p ^ n)) E (MonoidAlgebra.single t b)))) m w =
        b • TateModule.levelMap (AbelianVariety.endPointHom (𝒞.𝒥 n).J (End.toHom (E t))) m w := by
      rw [MonoidAlgebra.lift_single, AbelianVariety.endPointHom_toHom_zsmul]
      exact Subtype.ext (TateModule.levelMap_apply _ m w)
    rw [hv, hw]
    exact IsGlobalKummerPair.zsmul 𝒞 s χ hD hρ hχ ι hE hq hζ (h t v w hvw) b

/-- **Translation is the deck action on Kummer pairs, up to inversion** (draft §5,
splitglobal.tex l.141–151: "Here we use Shapiro on the geometric group and Kummer theory on the
curve. [...] Taking inverse limits gives (eq:metrogeo), compatible with the deck action up to
inversion"). For `θ_n` the action of `Δ/Δ_n` on the generic point of `C_{n,K̄}`
(`CoverTower.IsDeckLevel`), there is a sign `ε = ±1` such that translation by `t ∈ T/p^n`
(`levelDeckV` of `single t 1`) sends a global Kummer pair `(v, w)` to the pair
`(t v, τ_n(θ_n(t)^ε)_* w)`, where `τ_n(θ_n(t)^ε)` acts on `J_n` by
`SmoothProjCurve.AbelJacobiSystem.autAction`.

Proof sketch. Let `δ ∈ Δ` lift `t` and `δ̃ ∈ Gal(Ω/K̄ · F)` lift `δ`. Under Shapiro, `Sh(t v)` is
the character `u ↦ Sh(v)(δ u δ⁻¹)` of `Δ_n` (inner conjugation acts trivially on `H¹`;
Neukirch–Schmidt–Wingberg, *Cohomology of number fields*, Proposition 1.6.4). By Kummer theory
(J. S. Milne, *Étale cohomology*, III.4.11; compare
`Standard.KummerFixing.coe_kummerChar_conj`), a witness `(a, D)` of `(v, w)` gives the witness
`(δ̃⁻¹ a, δ̃⁻¹ D)` of `(t v, w')` with `w' = Σ δ̃⁻¹ D`. By `CoverTower.IsDeckLevel`, `δ̃⁻¹` acts on
the places of `K̄ · F_n` as `τ_n(θ_n t)^{±1}` on the points of `C_{n,K̄}`, and `deg D = 0`, so
`Σ δ̃⁻¹ D = τ_n(θ_n t)^{±1}_* Σ D` (`SmoothProjCurve.AbelJacobiSystem.autAction_eq`). The sign
comes from the conventions alone, so it is the same for all `n`, `m` and `t`.

Proof: from `HasShapiroKummer.levelDeckV_single`, `exists_algEquiv_coverGeomField` and
`CoverTower.map_abelSum_transport`, with `ε = 1`. -/
theorem CoverTower.exists_isGlobalKummerPair_levelDeckV_single (hF : IsCurveFunctionField K F)
    (hcont : Continuous f) (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h n, f (g * h) * (f g * f h)⁻¹ ∈ abelianLevel K F p n)
    (hρ : Continuous ρ) (hχ : Continuous χ)
    (hq : ∀ n : ℕ, IsOpen (gammaLevel ρ (p ^ n) : Set (Gamma ρ))) (ι : Kbar K F ≃ₐ[K] k̄ K)
    (hE : ∀ n, IsCurveFunctionField K (coverField f p n)) (ζ : ℕ → Ω F)
    (hζ : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m))
    {θ : ∀ n : ℕ, TLevel (GeomProP K F p) (p ^ n) ≃* 𝒞.Deck n}
    (hθ : ∀ n, 𝒞.IsDeckLevel ι n (θ n)) :
    ∃ ε : ℤˣ, ∀ (n m : ℕ) (t : TLevel (GeomProP K F p) (p ^ n))
      (v : (levelEdgeCoeffs p s χ (gammaLevel ρ (p ^ n)) m hρ hχ (hq n)).V)
      (w : TateModuleLevel p ((ofTC (𝒞.𝒥 n).J).Point (k̄ K)) m),
      IsGlobalKummerPair 𝒞 s χ (LevelEdgeLim.isTopologicallyFinitelyGenerated p hF) hρ hχ ι
        hE ζ n m (hq n) v w →
      IsGlobalKummerPair 𝒞 s χ (LevelEdgeLim.isTopologicallyFinitelyGenerated p hF) hρ hχ ι
        hE ζ n m (hq n) (levelDeckV p s χ n m hρ hχ (hq n) (MonoidAlgebra.single t 1) v)
        (TateModule.levelMap (AbelianVariety.endPointHom (𝒞.𝒥 n).J (End.toHom
          ((𝒞.𝒥 n).autAction (k̄ K) (𝒞.c₀ n) (𝒞.τ n (θ n t ^ (ε : ℤ)))))) m w) := by
  refine ⟨1, fun n m t v w h ↦ ?_⟩
  rw [Units.val_one, zpow_one]
  obtain ⟨a, D, hD₁, hD₂, hD₃⟩ := h
  -- `δ ∈ Gal(Ω/K̄ · F)` over `t`.
  obtain ⟨δ, rfl⟩ : ∃ δ : (res K F).ker,
      ((project K F p δ : GeomTate K F p) : TLevel (GeomProP K F p) (p ^ n)) = t := by
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective t
    obtain ⟨d, rfl⟩ := QuotientGroup.mk_surjective u
    obtain ⟨δ, rfl⟩ := project_surjective K F p d
    exact ⟨δ, rfl⟩
  -- `δ⁻¹` acts on `K̄ · F_n` as `φ`.
  obtain ⟨φ, hφ⟩ := exists_algEquiv_coverGeomField hF hcont hres (hab · · n) (inv_mem δ.2)
  have hp : 0 < p ^ m := pow_pos (Fact.out : p.Prime).pos m
  have hdeg : TauCeti.Divisor.degree D = 0 := by
    have h1 := congrArg TauCeti.Divisor.degree hD₁
    rw [map_zsmul, TauCeti.Divisor.degree_principal, smul_eq_mul] at h1
    exact (mul_eq_zero.mp h1).resolve_left (by exact_mod_cast hp.ne')
  refine ⟨Units.map (φ : coverGeomField f p n →* coverGeomField f p n) a,
    AbelKummer.transport (RingEquiv.refl (Kbar K F)) φ.toRingEquiv (fun c ↦ φ.commutes c) D,
    ?_, ?_, ?_⟩
  · rw [← map_zsmul, hD₁]
    exact AbelKummer.transport_principal _ _ _ _ a
  · rw [𝒞.map_abelSum_transport ι hE n (hθ n δ) φ hφ D hdeg, hD₂]
    exact (TateModule.levelMap_apply _ m w).symm
  · have hval : ((Units.map (φ : coverGeomField f p n →* coverGeomField f p n) a :
        coverGeomField f p n) : Ω F) = (δ : Gal(Ω F/F))⁻¹ ((a : coverGeomField f p n) : Ω F) :=
      hφ _
    rw [hval]
    exact HasShapiroKummer.levelDeckV_single s χ _ hρ hχ (hq n) δ.2 rfl ζ (hζ m).pow_eq_one hD₃

end Global

end SectionConjecture
