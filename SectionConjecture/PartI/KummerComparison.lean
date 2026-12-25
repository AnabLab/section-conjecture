import OAI.AlgebraicGeometry.AbelianScheme.TateComparison.CompatibleRootsOfUnity
import SectionConjecture.PartI.KummerClass
import SectionConjecture.PartI.KummerDeck
import SectionConjecture.PartI.KummerGalois
import SectionConjecture.PartI.KummerPartner
import SectionConjecture.PartI.KummerPairsTransition
import SectionConjecture.PartI.RetainedComparison

/-!
# The global comparison is the Kummer partner map

Ingredients of `exists_deckComparison_eq_of_isGlobalKummerPair` (`KummerGraph.lean`; draft §5,
splitglobal.tex l.137–152 and l.169–172). The comparison `e : V(T/p^n, m) ≃ J_n[p^m](K̄)` of a
`DeckComparison` is "Shapiro on the geometric group and Kummer theory on the curve" (l.141): it
sends a class `v` to its global Kummer partner (`IsGlobalKummerPair`), which exists by
`IsGlobalKummerPair.exists_partner`. This file shows that the partner is unique and that the
partner map is injective, and states the other properties of the comparison as properties of
Kummer pairs.

* `exists_compatible_primitiveRoots`: a compatible system `ζ_{m+1}^p = ζ_m` of primitive
  `p^m`-th roots of unity in an algebraically closed field of characteristic zero, from
  openai/math's `compatiblePrimitiveRoots`.
* `IsGlobalKummerPair.unique`: **the partner is unique**. Two witnesses `(a, D)` and `(a', D')`
  for the same class have `a' = a c^{p^m}` with `c ∈ (K̄ · F_n)ˣ`, since `a'/a` has trivial Kummer
  character on `Gal(Ω/K̄ · F_n)`; so `D' = D + div c` and `Σ D' = Σ D` by Abel's theorem.
* `IsGlobalKummerPair.eq_zero`: **the partner map is injective**. If `0` is a partner of `v`,
  then `D = div c` by Abel–Jacobi, `a / c^{p^m}` is a constant, hence a `p^m`-th power, so the
  Kummer character of `a` is trivial; then `Sh(v) = 0` and `v = 0` by Shapiro.

* `IsGlobalKummerPair.exists_class`: every point of `J_n[p^m](K̄)` is a partner (Kummer theory;
  J. S. Milne, *Étale cohomology*, III.4.11), from `KummerClass.lean`.
* `IsGlobalKummerPair.galois`: pairs are natural for `π₁(X)` (l.151–152), from
  `KummerGalois.lean`.
* `exists_deckData_isGlobalKummerPair`: the identification `θT : Δ^ab ≅ T_pJ_X` (S. Lang,
  *Abelian varieties*, Chapter VI, Theorem 3), under which translation is the deck action up to
  inversion (l.9–12, l.149–151), from the lemmas of `KummerDeck.lean`.

Stated with `sorry`: `IsGlobalKummerPair.push_transition`, the pushforward between levels is the
Jacobian norm (l.170–172).
-/

noncomputable section

namespace SectionConjecture

open CategoryTheory AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.AbelianVariety Standard.GeometricTower
open scoped Semidirect

local notation "k̄" => AlgebraicClosure

section Roots

open OAI.AlgebraicGeometry.AbelianScheme.TateComparison.CompatibleRootsOfUnity in
/-- **A compatible system of primitive `p`-power roots of unity** in an algebraically closed
field of characteristic zero: `ζ_m` is a primitive `p^m`-th root of unity and
`ζ_{m+1}^p = ζ_m`. From openai/math's `compatiblePrimitiveRoots`. -/
theorem exists_compatible_primitiveRoots (L : Type*) [Field L] [IsAlgClosed L] [CharZero L]
    (p : ℕ) [Fact p.Prime] :
    ∃ ζ : ℕ → L, (∀ m, IsPrimitiveRoot (ζ m) (p ^ m)) ∧ ∀ m, ζ (m + 1) ^ p = ζ m :=
  ⟨fun m ↦ (compatiblePrimitiveRoots p L m).val,
    fun m ↦ (compatiblePrimitiveRoots p L m).property, compatiblePrimitiveRoots_pow p L⟩

end Roots

section Global

variable {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero K] [CharZero F]
  {f : GK K F → Pi1 K F} {p : ℕ} [Fact p.Prime] (𝒞 : CoverTower f p)
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ρ : G →* ContinuousOut (GeomProP K F p)} (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ)
  [∀ n : ℕ, Finite (Gamma ρ ⧸ gammaLevel ρ (p ^ n))]

/-- **Global Kummer partners are unique** (draft §5, splitglobal.tex l.137–141, "Shapiro on the
geometric group and Kummer theory on the curve"). If `x` and `x'` are both partners of `v`
(`IsGlobalKummerPair`), with witnesses `(a, D)` and `(a', D')`, then `σ(α'/α) = α'/α` for all
`σ ∈ Gal(Ω/K̄ · F_n)` and `p^m`-th roots `α`, `α'` of `a`, `a'`, since both have the Kummer
character `ζ_m^{Sh(v)}`. So `c = α'/α` lies in `L_{Δ_n} = K̄ · F_n` (`levelField_geomTateLevel`),
`a' = a c^{p^m}` and `p^m D' = p^m (D + div c)`. Divisors have no torsion, so `D' = D + div c`, and
`Σ D' = Σ D` by Abel's theorem (`abelSum_coverAbel_principal`). -/
theorem IsGlobalKummerPair.unique (hF : IsCurveFunctionField K F) (hcont : Continuous f)
    (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h n, f (g * h) * (f g * f h)⁻¹ ∈ abelianLevel K F p n)
    (hρ : Continuous ρ) (hχ : Continuous χ)
    (hq : ∀ n : ℕ, IsOpen (gammaLevel ρ (p ^ n) : Set (Gamma ρ))) (ι : Kbar K F ≃ₐ[K] k̄ K)
    (hE : ∀ n, IsCurveFunctionField K (coverField f p n)) (ζ : ℕ → Ω F) {n m : ℕ}
    {v : (levelEdgeCoeffs p s χ (gammaLevel ρ (p ^ n)) m hρ hχ (hq n)).V}
    {x x' : TateModuleLevel p ((ofTC (𝒞.𝒥 n).J).Point (k̄ K)) m}
    (h : IsGlobalKummerPair 𝒞 s χ (LevelEdgeLim.isTopologicallyFinitelyGenerated p hF) hρ hχ ι
      hE ζ n m (hq n) v x)
    (h' : IsGlobalKummerPair 𝒞 s χ (LevelEdgeLim.isTopologicallyFinitelyGenerated p hF) hρ hχ ι
      hE ζ n m (hq n) v x') :
    x = x' := by
  obtain ⟨a, D, hD₁, hD₂, hD₃⟩ := h
  obtain ⟨a', D', hD₁', hD₂', hD₃'⟩ := h'
  have hp : 0 < p ^ m := pow_pos (Fact.out : p.Prime).pos m
  have hFn := isFunctionField_coverGeomField (hE n)
  -- `L_{Δ_n} = K̄ · F_n`
  have hVeq : levelField (geomStab s (gammaLevel ρ (p ^ n))) = coverGeomFieldF f p n := by
    rw [geomStab_gammaLevel s n, levelField_geomTateLevel p hF f hcont hres n (hab · · n),
      coverGeomFieldF_eq]
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq ((a : coverGeomField f p n) : Ω F) hp
  obtain ⟨α', hα'⟩ := IsAlgClosed.exists_pow_nat_eq ((a' : coverGeomField f p n) : Ω F) hp
  have ha0 : ((a : coverGeomField f p n) : Ω F) ≠ 0 := by simp
  have ha0' : ((a' : coverGeomField f p n) : Ω F) ≠ 0 := by simp
  have hα0 : α ≠ 0 := fun h0 ↦ ha0 (by rw [← hα, h0, zero_pow hp.ne'])
  have hα0' : α' ≠ 0 := fun h0 ↦ ha0' (by rw [← hα', h0, zero_pow hp.ne'])
  -- `c = α'/α` is fixed by `Gal(Ω/K̄ · F_n)`, so it lies in `K̄ · F_n`
  have hc : α' / α ∈ coverGeomField f p n := by
    have hmem : α' / α ∈ levelField (geomStab s (gammaLevel ρ (p ^ n))) := by
      refine (IntermediateField.mem_fixedField_iff _ _).mpr fun σ hσ ↦ ?_
      have h1 := hD₃ α hα σ hσ
      have hk : ζ m ^ (stabValue s χ (LevelEdgeLim.isTopologicallyFinitelyGenerated p hF) hρ hχ
          _ (hq n) (inr_mem_gammaLevel n) m v σ hσ).val ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at h1
        exact hα0 ((map_eq_zero_iff σ σ.injective).mp h1)
      rw [map_div₀, h1, hD₃' α' hα' σ hσ, mul_div_mul_left _ _ hk]
    exact (mem_coverGeomFieldF f p n).mp (hVeq ▸ hmem)
  let c : (coverGeomField f p n)ˣ :=
    Units.mk0 ⟨α' / α, hc⟩ fun h0 ↦ div_ne_zero hα0' hα0 (congrArg Subtype.val h0)
  have hac : a' = a * c ^ (p ^ m) := by
    refine Units.ext (Subtype.ext ?_)
    change ((a' : coverGeomField f p n) : Ω F) =
      ((a : coverGeomField f p n) : Ω F) * (α' / α) ^ (p ^ m)
    rw [div_pow, hα, hα', mul_div_cancel₀ _ ha0]
  -- `D' = D + div c`, so `Σ D' = Σ D` by Abel's theorem
  have hDD : D' = D + TauCeti.Divisor.principal hFn c := by
    have hpm : ((p ^ m : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hp.ne'
    refine smul_right_injective _ hpm ?_
    change ((p ^ m : ℕ) : ℤ) • D' = ((p ^ m : ℕ) : ℤ) • (D + TauCeti.Divisor.principal hFn c)
    rw [hD₁', hac, TauCeti.Divisor.principal_mul, smul_add, hD₁, ← zpow_natCast,
      TauCeti.Divisor.principal_zpow]
  apply Subtype.ext
  rw [← hD₂, ← hD₂', hDD, map_add, abelSum_coverAbel_principal, add_zero]

/-- **The partner map is injective** (draft §5, splitglobal.tex l.137–141): if `0` is a global
Kummer partner of `v`, then `v = 0`. Let `(a, D)` be a witness. Then `Σ D = 0` and `deg D = 0`
(`p^m deg D = deg (div a) = 0`), so `D = div c` by Abel–Jacobi (`JacobianData.abel_jacobi`).
Then `div (a / c^{p^m}) = 0`, so `a / c^{p^m}` is a constant
(`TauCeti.Divisor.principal_eq_zero_iff_mem_algebraicClosure`), and a `p^m`-th power of a
constant `μ ∈ K̄`. So `α = μ c ∈ K̄ · F_n` is a `p^m`-th root of `a` fixed by
`Gal(Ω/K̄ · F_n)`, and `ζ_m^{Sh(v)(σ̄)} = 1` for every `σ` there. As `ζ_m` is a primitive
`p^m`-th root of unity, `Sh(v)` vanishes on the image `Δ_n` of `Gal(Ω/K̄ · F_n)`
(`project_surjective`), and `v = 0` by Shapiro (`levelShapiro`). -/
theorem IsGlobalKummerPair.eq_zero (hF : IsCurveFunctionField K F) (hcont : Continuous f)
    (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h n, f (g * h) * (f g * f h)⁻¹ ∈ abelianLevel K F p n)
    (hρ : Continuous ρ) (hχ : Continuous χ)
    (hq : ∀ n : ℕ, IsOpen (gammaLevel ρ (p ^ n) : Set (Gamma ρ))) (ι : Kbar K F ≃ₐ[K] k̄ K)
    (hE : ∀ n, IsCurveFunctionField K (coverField f p n)) (ζ : ℕ → Ω F) {n m : ℕ}
    (hζ : IsPrimitiveRoot (ζ m) (p ^ m))
    {v : (levelEdgeCoeffs p s χ (gammaLevel ρ (p ^ n)) m hρ hχ (hq n)).V}
    (h : IsGlobalKummerPair 𝒞 s χ (LevelEdgeLim.isTopologicallyFinitelyGenerated p hF) hρ hχ ι
      hE ζ n m (hq n) v 0) :
    v = 0 := by
  obtain ⟨a, D, hD₁, hD₂, hD₃⟩ := h
  have hp : 0 < p ^ m := pow_pos (Fact.out : p.Prime).pos m
  have : NeZero (p ^ m) := ⟨hp.ne'⟩
  have hFn := isFunctionField_coverGeomField (hE n)
  have := isFractionRing_coverGeomField (hE n)
  have : IsAlgClosed (Kbar K F) := IsAlgClosure.isAlgClosed K
  -- `Σ D = 0` and `deg D = 0`, so `D = div c` by Abel–Jacobi
  have hsum : AbelKummer.abelSum (coverAbel 𝒞 ι hE n) D = 0 := by
    have h0 := congrArg ((ofTC (𝒞.𝒥 n).J).map ι.symm.toAlgHom) hD₂
    rwa [← SAV.AbVar.map_comp, AlgEquiv.symm_comp, SAV.AbVar.map_id, ZeroMemClass.coe_zero,
      map_zero] at h0
  have hdeg : TauCeti.Divisor.degree D = 0 := by
    have h1 := congrArg TauCeti.Divisor.degree hD₁
    rw [map_zsmul, TauCeti.Divisor.degree_principal, smul_eq_mul] at h1
    exact (mul_eq_zero.mp h1).resolve_left (by exact_mod_cast hp.ne')
  obtain ⟨c, hc⟩ := ((𝒞.𝒥 n).toJacobianData.abel_jacobi (𝒞.ηC n) (𝒞.flat_ηC n) (𝒞.mono_ηC n)
    hFn (SmoothProjCurve.extendPoint ι.symm.toAlgHom (𝒞.c₀ n))).2.1 D hdeg hsum
  -- `div (a / c^{p^m}) = 0`, so `a / c^{p^m}` is a constant, in `K̄`
  have hz : TauCeti.Divisor.principal hFn (a / c ^ (p ^ m)) = 0 := by
    rw [TauCeti.Divisor.principal_div, ← zpow_natCast, TauCeti.Divisor.principal_zpow, hc, hD₁,
      sub_self]
  rw [TauCeti.Divisor.principal_eq_zero_iff_mem_algebraicClosure, mem_algebraicClosure_iff] at hz
  have hzK : IsAlgebraic K (((a / c ^ (p ^ m) : (coverGeomField f p n)ˣ) :
      coverGeomField f p n) : Ω F) :=
    (hz.algHom (coverGeomField f p n).val).restrictScalars K
  -- `a / c^{p^m} = μ^{p^m}` with `μ ∈ K̄`, and `α = μ c` is a `p^m`-th root of `a`
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq
    (((a / c ^ (p ^ m) : (coverGeomField f p n)ˣ) : coverGeomField f p n) : Ω F) hp
  have hμK : μ ∈ Kbar K F := mem_algebraicClosure_iff.mpr (IsAlgebraic.of_pow hp (hμ ▸ hzK))
  have hc0 : ((c : coverGeomField f p n) : Ω F) ≠ 0 := by simp
  have hα : (μ * ((c : coverGeomField f p n) : Ω F)) ^ (p ^ m) =
      ((a : coverGeomField f p n) : Ω F) := by
    rw [mul_pow, hμ, Units.val_div_eq_div_val, IntermediateField.coe_div, Units.val_pow_eq_pow_val,
      IntermediateField.coe_pow, div_mul_cancel₀ _ (pow_ne_zero _ hc0)]
  have hα0 : μ * ((c : coverGeomField f p n) : Ω F) ≠ 0 := by
    intro h0
    rw [h0, zero_pow hp.ne'] at hα
    exact (show ((a : coverGeomField f p n) : Ω F) ≠ 0 by simp) hα.symm
  -- `α ∈ K̄ · F_n = L_{Δ_n}` is fixed by `Gal(Ω/K̄ · F_n)`, so `Sh(v)` vanishes there
  have hVeq : levelField (geomStab s (gammaLevel ρ (p ^ n))) = coverGeomFieldF f p n := by
    rw [geomStab_gammaLevel s n, levelField_geomTateLevel p hF f hcont hres n (hab · · n),
      coverGeomFieldF_eq]
  have hαL : μ * ((c : coverGeomField f p n) : Ω F) ∈
      levelField (geomStab s (gammaLevel ρ (p ^ n))) := by
    refine mul_mem (constants_mem_levelField _ ⟨μ, hμK⟩) ?_
    rw [hVeq]
    exact (mem_coverGeomFieldF f p n).mpr (c : coverGeomField f p n).2
  have hsv : ∀ (σ : Gal(Ω F/F)) (hσ : σ ∈ geomPreimage K F p (geomStab s (gammaLevel ρ (p ^ n)))),
      stabValue s χ (LevelEdgeLim.isTopologicallyFinitelyGenerated p hF) hρ hχ _ (hq n)
        (inr_mem_gammaLevel n) m v σ hσ = 0 := by
    intro σ hσ
    have h1 := hD₃ _ hα σ hσ
    rw [(IntermediateField.mem_fixedField_iff _ _).mp hαL σ hσ] at h1
    have h2 := mul_right_cancel₀ hα0 ((one_mul _).trans h1)
    rw [eq_comm, hζ.pow_eq_one_iff_dvd] at h2
    exact (ZMod.val_eq_zero _).mp (Nat.eq_zero_of_dvd_of_lt h2 (ZMod.val_lt _))
  -- every element of the Shapiro stabilizer is the image of such a `σ`, so `Sh(v) = 0`
  have := totallyDisconnectedSpace_geomKernel ρ (LevelEdgeLim.isTopologicallyFinitelyGenerated p hF)
  have hsvd : ∀ (d : GeomProP K F p) (hdV : d ∈ geomStab s (gammaLevel ρ (p ^ n))),
      Multiplicative.toAdd (Additive.toMul (levelShapiro p s χ (gammaLevel ρ (p ^ n)) m hρ hχ
        (hq n) (inr_mem_gammaLevel n) v) ⟨inclK d, hdV⟩) = 0 := by
    intro d hdV
    obtain ⟨g, rfl⟩ := project_surjective K F p d
    exact hsv g.1 ((mem_geomPreimage _).mpr ⟨g.2, hdV⟩)
  have hsvu : ∀ u : levelStab s (gammaLevel ρ (p ^ n)), Multiplicative.toAdd (Additive.toMul
      (levelShapiro p s χ (gammaLevel ρ (p ^ n)) m hρ hχ (hq n) (inr_mem_gammaLevel n) v) u) =
        0 := by
    rintro ⟨u, hu⟩
    obtain ⟨d, rfl⟩ := (OuterPullback.incl ρ).rangeRestrict_surjective u
    exact hsvd d hu
  refine (levelShapiro p s χ (gammaLevel ρ (p ^ n)) m hρ hχ (hq n)
    (inr_mem_gammaLevel n)).injective ?_
  rw [map_zero]
  exact Additive.toMul.injective (ContinuousMonoidHom.ext fun u ↦
    Multiplicative.toAdd.injective ((hsvu u).trans toAdd_one.symm))

/-- **Every point of `J_n[p^m](K̄)` is a global Kummer partner** (draft §5, splitglobal.tex
l.141–149: "Here we use Shapiro on the geometric group and Kummer theory on the curve. The
geometric subgroup fixing the distinguished origin is the pro-`p` group of `C_n`, by the same
cofinality of normal covers"), in the setting of `exists_deckComparison_isGlobalKummerPair`, for a
primitive `p^m`-th root of unity `ζ_m`: every `x ∈ J_n[p^m](K̄)` is the partner of some class
`v ∈ V(T/p^n, m)` (`IsGlobalKummerPair`). Under Shapiro this is the surjectivity of the Kummer
map `H¹(Δ_n, μ_{p^m}) → Pic⁰(C_{n,K̄})[p^m]` (J. S. Milne, *Étale cohomology*, Princeton, 1980,
Chapter III, Proposition 4.11).

Proof sketch. By Abel–Jacobi (`JacobianData.abel_jacobi`), `ι⁻¹ x = Σ D` for a divisor `D` of
degree zero of `K̄ · F_n`; then `Σ (p^m D) = 0`, so `p^m D = div a` for some `a`. As `p^m`
divides the order of `a` at every place, the inertia groups fix the `p^m`-th roots `α` of `a`:
this is the converse of `mem_divisibleUnits_of_inertia_fixes`, which
`Standard.KummerCharacters.inertia_apply_root` and `Standard.KummerCharacters.exists_unit_of_dvd`
prove for `K̄ · F` in place of `K̄ · F_n`. So the Kummer character `σ ↦ σ α / α = ζ_m^{ψ(σ)}` of
`Gal(Ω/K̄ · F_n) = Gal(Ω/L_{Δ_n})` (`levelField_geomTateLevel`, `fixingSubgroup_levelField`) is
continuous and kills inertia, hence factors through `Δ_n` (`exists_comp_geomPreimageProj`).
As `2 ≤ genus K F`, the centre of `Δ` is trivial (`center_geomProP_eq_bot`), so `incl` is
injective (`OuterPullback.incl_injective`) and `Δ_n ≅ levelStab`; hence `ψ = Sh(v)` for some `v`
(`levelShapiro`).

Proof: from `JacobianData.abel_jacobi` and `exists_hasShapiroKummer_of_zsmul_eq`. -/
theorem IsGlobalKummerPair.exists_class (hF : IsCurveFunctionField K F)
    (hg : 2 ≤ genus K F) (hcont : Continuous f) (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h n, f (g * h) * (f g * f h)⁻¹ ∈ abelianLevel K F p n)
    (hρ : Continuous ρ) (hχ : Continuous χ)
    (hq : ∀ n : ℕ, IsOpen (gammaLevel ρ (p ^ n) : Set (Gamma ρ))) (ι : Kbar K F ≃ₐ[K] k̄ K)
    (hE : ∀ n, IsCurveFunctionField K (coverField f p n)) (ζ : ℕ → Ω F) {n m : ℕ}
    (hζ : IsPrimitiveRoot (ζ m) (p ^ m)) (x : TateModuleLevel p ((ofTC (𝒞.𝒥 n).J).Point (k̄ K)) m) :
    ∃ v, IsGlobalKummerPair 𝒞 s χ (LevelEdgeLim.isTopologicallyFinitelyGenerated p hF) hρ hχ ι
      hE ζ n m (hq n) v x := by
  have hFn := isFunctionField_coverGeomField (hE n)
  have := isFractionRing_coverGeomField (hE n)
  have : IsAlgClosed (Kbar K F) := IsAlgClosure.isAlgClosed K
  have hAJ := (𝒞.𝒥 n).toJacobianData.abel_jacobi (𝒞.ηC n) (𝒞.flat_ηC n) (𝒞.mono_ηC n) hFn
    (SmoothProjCurve.extendPoint ι.symm.toAlgHom (𝒞.c₀ n))
  -- Jacobi inversion: `ι⁻¹ x = Σ D` for a divisor `D` of degree zero
  obtain ⟨D, hdeg, hsum⟩ := hAJ.2.2 ((ofTC (𝒞.𝒥 n).J).map ι.symm.toAlgHom x)
  have hsum' : AbelKummer.abelSum (coverAbel 𝒞 ι hE n) D =
      (ofTC (𝒞.𝒥 n).J).map ι.symm.toAlgHom x := hsum
  -- Abel: `Σ (p^m D) = ι⁻¹ (p^m x) = 0` and `deg (p^m D) = 0`, so `p^m D = div a`
  obtain ⟨a, ha⟩ := hAJ.2.1 (((p ^ m : ℕ) : ℤ) • D) (by rw [map_zsmul, hdeg, smul_zero]) (by
    change AbelKummer.abelSum (coverAbel 𝒞 ι hE n) _ = 0
    rw [map_zsmul, hsum', ← map_zsmul, (Submodule.mem_torsionBy_iff _ _).1 x.2, map_zero])
  -- `a` has the Kummer character `ζ_m^{Sh(v)}` for some `v`
  obtain ⟨v, hv⟩ := exists_hasShapiroKummer_of_zsmul_eq s χ hF hg hcont hres (hab · · n) (hE n)
    (LevelEdgeLim.isTopologicallyFinitelyGenerated p hF) hρ hχ (hq n) ζ hζ a D ha.symm
  refine ⟨v, a, D, ha.symm, ?_, hv⟩
  rw [hsum', ← SAV.AbVar.map_comp, AlgEquiv.comp_symm, SAV.AbVar.map_id]

/-- **Global Kummer pairs are natural for `π₁(X)`** (draft §5, splitglobal.tex l.151–152: "The
induced arithmetic action is that of the pointed cover"), in the setting of
`exists_deckComparison_isGlobalKummerPair`, for a primitive `p^m`-th root of unity `ζ_m`. If `x`
is a partner of `v` (`IsGlobalKummerPair`), then for `y ∈ π₁(X)` with image `g ∈ G_K`,
`ι g ι⁻¹ (x)` is a partner of `r(y) • v`, where `r = toDescended`. This is the field `galois` of
`LevelComparison` for the partner map.

Proof sketch. `incl Δ` acts trivially on `V`, and `r(d) = incl(d̄)` for `d ∈ Δ_X`
(`toDescended_of_mem`), so we may replace `y` by `f(g)`; then `s(r(f g)) = inr(π g)` (`hs`) fixes
the origin of `T/p^n`, and by Shapiro `Sh(r(f g) • v)(u) = χ(π g) Sh(v)(r(f g)⁻¹ u r(f g))`. Let
`γ ∈ Gal(Ω/F)` lift `f(g)`. Since `f(g) ∈ coverSubgroup f p n`, `γ` fixes `F_n`, so it preserves
`K̄ · F_n` and acts on `K̄` as `g`. If `(a, D)` is a witness for `(v, x)`, then `(γ a, γ D)` is
one for `(r(f g) • v, ι g ι⁻¹ (x))`: `div (γ a) = p^m γ D`; `Σ γ D = g (Σ D)` since `C_n` is
defined over `K` and `D` has degree zero, so that `Σ D` does not depend on the base point
(`abelValue_specMap`, `abelSum_transport_add`); and `γ a` has the Kummer character
`σ ↦ ζ_m^{χ(π g) Sh(v)(γ⁻¹ σ γ)}` (`project_conj`, `Standard.KummerFixing.coe_kummerChar_conj`),
as `γ ζ_m = ζ_m^{χ(π g)}` by `hcyc` (J. S. Milne, *Étale cohomology*, Princeton, 1980,
Chapter III, Proposition 4.11, for the Galois equivariance of the Kummer sequence).

Proof: from `mk_toDescended_eq_of_pi1Res_eq` and `IsGlobalKummerPair.galois_section`. -/
theorem IsGlobalKummerPair.galois (hF : IsCurveFunctionField K F) (hcont : Continuous f)
    (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h n, f (g * h) * (f g * f h)⁻¹ ∈ abelianLevel K F p n)
    (π : GK K F →* G) (hπ : ρ.comp (π.comp (pi1Res K F)) = outerPi1 K F p)
    (hs : ∀ g, s.toHom (toDescended ρ (π.comp (pi1Res K F)) hπ (f g)) =
      SemidirectProduct.inr (π g))
    (hcyc : ∀ g, χ (π g) = cyclotomicCharacter (Kbar K F) p g.toRingEquiv)
    (hρ : Continuous ρ) (hχ : Continuous χ)
    (hq : ∀ n : ℕ, IsOpen (gammaLevel ρ (p ^ n) : Set (Gamma ρ))) (ι : Kbar K F ≃ₐ[K] k̄ K)
    (hE : ∀ n, IsCurveFunctionField K (coverField f p n)) (ζ : ℕ → Ω F) {n m : ℕ}
    (hζ : IsPrimitiveRoot (ζ m) (p ^ m)) (y : Pi1 K F)
    {v : (levelEdgeCoeffs p s χ (gammaLevel ρ (p ^ n)) m hρ hχ (hq n)).V}
    {x : TateModuleLevel p ((ofTC (𝒞.𝒥 n).J).Point (k̄ K)) m}
    (h : IsGlobalKummerPair 𝒞 s χ (LevelEdgeLim.isTopologicallyFinitelyGenerated p hF) hρ hχ ι
      hE ζ n m (hq n) v x) :
    IsGlobalKummerPair 𝒞 s χ (LevelEdgeLim.isTopologicallyFinitelyGenerated p hF) hρ hχ ι hE ζ n m
      (hq n) ((QuotientGroup.mk (toDescended ρ (π.comp (pi1Res K F)) hπ y) :
        OuterPullback ρ ⧸ geomKernel ρ) • v)
      (TateModule.levelMap ((ofTC (𝒞.𝒥 n).J).map (ι.autCongr (pi1Res K F y)).toAlgHom) m x) := by
  rw [mk_toDescended_eq_of_pi1Res_eq π hπ (hres (pi1Res K F y)).symm]
  exact IsGlobalKummerPair.galois_section 𝒞 s χ _ hρ hχ ι hE hres π hπ hs hcyc ζ (hq n)
    hζ.pow_eq_one _ h

/-- **Global Kummer pairs push forward along the transition maps** (draft §5, splitglobal.tex
l.170–172: "The classes are compatible by Jacobian norm since the permutation pushforward on
geometric degree one is precisely the Kummer norm"), in the setting of
`exists_deckComparison_isGlobalKummerPair`, for a primitive `p^m`-th root of unity `ζ_m` and
`n ≤ n'`. If `x` is a partner of `v` at the level `T/p^{n'}` (`IsGlobalKummerPair`), then the
Jacobian norm `π_* x` along the transition map `C_{n'} → C_n` (`CoverTower.transition`,
`SmoothProjCurve.AbelJacobiSystem.pushforward`) is a partner of the pushforward of `v` to the
level `T/p^n` (`levelEdgeCoeffsPush`). This is the field `push` of `LevelComparison` for the
partner map.

Proof sketch. If `(a, D)` is a witness for `(v, x)`, then `(N a, N D)` is one for the pushforward,
where `N` is the norm from `K̄ · F_{n'}` to `K̄ · F_n` (`F_n ⊆ F_{n'}`, `CoverTower.ηC_transition`):
* `div (N a) = N (div a) = p^m N D` (`WeilReciprocity.principal_normU`);
* `a ↦ N a` on Kummer characters is the transfer from `Gal(Ω/K̄ · F_n)` to `Gal(Ω/K̄ · F_{n'})`
  (`Standard.KummerFixing.kummerChar_norm_eq_transfer`, `hasKummer_norm`; J. S. Milne, *Étale
  cohomology*, Princeton, 1980, V.1.12), and the pushforward of `v` is the transfer
  from `Δ_n` to `Δ_{n'}` under Shapiro (`levelShapiro_push`), as in the proof of
  `IsGlobalKummerPair.push`;
* `Σ N D = π_* (Σ D)`: on degree-zero divisors of `C_{n',K̄}` over the algebraically closed `K̄`,
  `N` is the pushforward of points along `C_{n'} → C_n`, and `π_*` is compatible with the
  Abel–Jacobi maps (`SmoothProjCurve.AbelJacobiSystem.abelJacobi_pushforward`).

Proof: from `WeilReciprocity.principal_normU`, `abelSum_coverAbel_divisorNorm` and
`hasShapiroKummer_normU`. -/
theorem IsGlobalKummerPair.push_transition (hF : IsCurveFunctionField K F) (hcont : Continuous f)
    (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h n, f (g * h) * (f g * f h)⁻¹ ∈ abelianLevel K F p n)
    (hρ : Continuous ρ) (hχ : Continuous χ)
    (hq : ∀ n : ℕ, IsOpen (gammaLevel ρ (p ^ n) : Set (Gamma ρ))) (ι : Kbar K F ≃ₐ[K] k̄ K)
    (hE : ∀ n, IsCurveFunctionField K (coverField f p n)) (ζ : ℕ → Ω F) {n n' m : ℕ}
    (hn : n ≤ n') (hζ : IsPrimitiveRoot (ζ m) (p ^ m))
    {v : (levelEdgeCoeffs p s χ (gammaLevel ρ (p ^ n')) m hρ hχ (hq n')).V}
    {x : TateModuleLevel p ((ofTC (𝒞.𝒥 n').J).Point (k̄ K)) m}
    (h : IsGlobalKummerPair 𝒞 s χ (LevelEdgeLim.isTopologicallyFinitelyGenerated p hF) hρ hχ ι
      hE ζ n' m (hq n') v x) :
    IsGlobalKummerPair 𝒞 s χ (LevelEdgeLim.isTopologicallyFinitelyGenerated p hF) hρ hχ ι hE ζ n m
      (hq n) ((levelEdgeCoeffsPush p s χ m (gammaLevel_le_of_dvd (pow_dvd_pow p hn)) hρ hχ (hq n')
        (hq n)).u v)
      (TateModule.levelMap (AbelianVariety.pointHom
        ((𝒞.𝒥 n').pushforward (𝒞.𝒥 n) (𝒞.transition hn)) (k̄ K)) m x) := by
  obtain ⟨a, D, hDa, hDx, hk⟩ := h
  -- the inclusion `K̄ · F_n ⊆ K̄ · F_{n'}`
  have hmono := coverGeomField_mono f p hn
  let : Algebra (coverGeomField f p n) (coverGeomField f p n') :=
    (IntermediateField.inclusion hmono).toRingHom.toAlgebra
  have : IsScalarTower (Kbar K F) (coverGeomField f p n) (coverGeomField f p n') :=
    IsScalarTower.of_algebraMap_eq fun x ↦ ((IntermediateField.inclusion hmono).commutes x).symm
  have hinc : ∀ x : coverGeomField f p n,
      ((algebraMap _ (coverGeomField f p n') x : coverGeomField f p n') : Ω F) = x :=
    IntermediateField.coe_inclusion hmono
  have := finiteDimensional_coverGeomField (hE n') hinc
  have : IsAlgClosed (Kbar K F) := IsAlgClosure.isAlgClosed K
  -- `(N a, N D)` is a witness for the pushforward
  refine ⟨WeilReciprocity.normU (coverGeomField f p n) a,
    WeilReciprocity.divisorNorm (Kbar K F) (coverGeomField f p n) (coverGeomField f p n') D, ?_,
    ?_, hasShapiroKummer_normU s χ hF hcont hres hab _ hρ hχ hq ζ hn hζ.pow_eq_one hinc v a hk⟩
  · rw [← map_zsmul, hDa, WeilReciprocity.principal_normU]
  · have hdeg : TauCeti.Divisor.degree D = 0 := by
      have h1 := congrArg TauCeti.Divisor.degree hDa
      rw [map_zsmul, TauCeti.Divisor.degree_principal, smul_eq_mul] at h1
      exact (mul_eq_zero.mp h1).resolve_left
        (by exact_mod_cast (pow_pos (Fact.out : p.Prime).pos m).ne')
    rw [abelSum_coverAbel_divisorNorm 𝒞 ι hE hn hinc D hdeg, TateModule.levelMap_apply, ← hDx,
      AbelianVariety.pointHom_map]

/-- **The identification `T ≅ T_pJ_X` and the deck action** (draft §5, splitglobal.tex
l.9–12, the covers `C_n` with geometric deck group `J_X[p^n]`, and l.149–151: "Taking inverse
limits gives (eq:metrogeo), compatible with the deck action up to inversion"), in the setting of
`exists_deckComparison_isGlobalKummerPair`, for a system `ζ` of primitive `p^m`-th roots of
unity. There are `θT : T = Δ^ab ≅ T_pJ_X`, its reductions `θ n : T/p^n ≅ J_X[p^n]`
(`θ n (t mod p^n) = θT t mod p^n`), equivariant for `π₁(X)` acting through `r = toDescended` on
`T/p^n` and through `G_K` and `ι` on `J_X[p^n]`, and a sign `ε = ±1` such that global Kummer pairs
(`IsGlobalKummerPair`) are compatible with the deck action: if `w` is a partner of `v`, then the
action of `x ∈ ℤ[T/p^n]` on `J_n` through `t ↦ θ_n(t)^ε` and the deck transformations
(`CoverTower.τ`, `SmoothProjCurve.AbelJacobiSystem.autAction`) sends `w` to a partner of the
translate of `v` by `x` (`levelDeckV`). These are the fields `θT`, `θ`, `θ_mk`, `θ_galois`, `ε`
and `deck` of `DeckComparison` for the partner map.

Proof sketch. `θT` is the identification of `Δ^ab` with `T_pJ_X` (S. Lang, *Abelian varieties*,
Interscience, 1959, Chapter VI, Theorem 3; compare
`Standard.exists_geometricAbelianization_tateModule`), normalised so that
`Δ/Δ_n = Gal(K̄ · F_n/K̄ · F)` acts on `C_{n,K̄}` through `θ n` and `CoverTower.τ` (the deck
transformations of the pullback of `[p^n]` along the Abel map at `x₀`, with
`φ_n ∘ τ_n(t) = φ_n + t`). It is equivariant since `σ τ_n(t) σ⁻¹ = τ_n(σ t)`. Under Shapiro,
translation by `t` is conjugation of the characters of `Δ_n` by a lift `δ ∈ Δ` of `t`; under
Kummer theory (`Standard.KummerFixing.coe_kummerChar_conj`) it sends a witness `(a, D)` to
`(δ^{±1} a, δ^{±1} D)`, and `Σ δ D` is the image of `Σ D` under `τ_*` for the deck
transformation `τ` that `δ` induces on `C_{n,K̄}` (`AbelJacobiSystem.autAction`, which does not
depend on the base point, `AbelJacobiSystem.autAction_eq`). The sign `ε` collects the
inversions.

Proof: from `CoverTower.exists_isDeckLevel`, `CoverTower.IsDeckLevel.apply_levelAut`,
`CoverTower.exists_isGlobalKummerPair_levelDeckV_single` and
`IsGlobalKummerPair.levelDeckV_of_single`. -/
theorem exists_deckData_isGlobalKummerPair (hF : IsCurveFunctionField K F)
    (hg : 2 ≤ genus K F) (hcont : Continuous f) (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h n, f (g * h) * (f g * f h)⁻¹ ∈ abelianLevel K F p n)
    (π : GK K F →* G) (hπ : ρ.comp (π.comp (pi1Res K F)) = outerPi1 K F p)
    (hs : ∀ g, s.toHom (toDescended ρ (π.comp (pi1Res K F)) hπ (f g)) =
      SemidirectProduct.inr (π g))
    (hcyc : ∀ g, χ (π g) = cyclotomicCharacter (Kbar K F) p g.toRingEquiv)
    (hρ : Continuous ρ) (hχ : Continuous χ)
    (hq : ∀ n : ℕ, IsOpen (gammaLevel ρ (p ^ n) : Set (Gamma ρ))) (ι : Kbar K F ≃ₐ[K] k̄ K)
    (hE : ∀ n, IsCurveFunctionField K (coverField f p n)) (ζ : ℕ → Ω F)
    (hζ : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m)) :
    ∃ (θT : Additive (TopologicalAbelianization (GeomProP K F p)) ≃+ 𝒞.T)
      (θ : ∀ n : ℕ, TLevel (GeomProP K F p) (p ^ n) ≃* 𝒞.Deck n),
      (∀ (n : ℕ) (t : TopologicalAbelianization (GeomProP K F p)),
        θ n (t : TLevel (GeomProP K F p) (p ^ n)) =
          Multiplicative.ofAdd (TateModule.proj n (θT (Additive.ofMul t)))) ∧
      (∀ (n : ℕ) (y : Pi1 K F) (t : TLevel (GeomProP K F p) (p ^ n)),
        θ n (levelAut ρ (p ^ n) (AbelianSplitting.toGammaHom ρ s
          (toDescended ρ (π.comp (pi1Res K F)) hπ y)).right t) =
          Multiplicative.ofAdd (TateModule.levelMap ((ofTC 𝒞.𝒥X.J).map
            (ι.autCongr (pi1Res K F y)).toAlgHom) n (Multiplicative.toAdd (θ n t)))) ∧
      ∃ ε : ℤˣ, ∀ (n m : ℕ) (x : MonoidAlgebra ℤ (TLevel (GeomProP K F p) (p ^ n)))
        (v : (levelEdgeCoeffs p s χ (gammaLevel ρ (p ^ n)) m hρ hχ (hq n)).V)
        (w : TateModuleLevel p ((ofTC (𝒞.𝒥 n).J).Point (k̄ K)) m),
        IsGlobalKummerPair 𝒞 s χ (LevelEdgeLim.isTopologicallyFinitelyGenerated p hF) hρ hχ ι
          hE ζ n m (hq n) v w →
        IsGlobalKummerPair 𝒞 s χ (LevelEdgeLim.isTopologicallyFinitelyGenerated p hF) hρ hχ ι
          hE ζ n m (hq n) (levelDeckV p s χ n m hρ hχ (hq n) x v)
          (TateModule.levelMap (AbelianVariety.endPointHom (𝒞.𝒥 n).J (End.toHom
            (MonoidAlgebra.lift ℤ (AbelianVariety.End ((𝒞.𝒥 n).J.baseChange (k̄ K)))
              (TLevel (GeomProP K F p) (p ^ n))
              (((𝒞.𝒥 n).autAction (k̄ K) (𝒞.c₀ n)).comp ((𝒞.τ n).comp
                ((zpowGroupHom (ε : ℤ)).comp (θ n).toMonoidHom))) x))) m w) := by
  obtain ⟨θT, θ, hθmk, hθ⟩ := 𝒞.exists_isDeckLevel hF hcont hres hab ι
  obtain ⟨ε, hε⟩ := 𝒞.exists_isGlobalKummerPair_levelDeckV_single s χ hF hcont hres hab hρ hχ hq
    ι hE ζ hζ hθ
  refine ⟨θT, θ, hθmk, fun n ↦ (hθ n).apply_levelAut s hF hcont hres hab π hπ, ε,
    fun n m x v w hvw ↦ ?_⟩
  refine IsGlobalKummerPair.levelDeckV_of_single 𝒞 s χ _ hρ hχ ι hE (hq n) (hζ m).pow_eq_one
    (((𝒞.𝒥 n).autAction (k̄ K) (𝒞.c₀ n)).comp ((𝒞.τ n).comp
      ((zpowGroupHom (ε : ℤ)).comp (θ n).toMonoidHom))) (fun t v w h ↦ ?_) x hvw
  exact hε n m t v w h

end Global

end SectionConjecture

end
