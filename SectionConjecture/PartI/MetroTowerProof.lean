import SectionConjecture.PartI.MetroTower
import SectionConjecture.PartI.SplitRankGamma
import SectionConjecture.PartI.KummerCostClasses
import SectionConjecture.PartI.PairClassLinear
import SectionConjecture.PartI.MetroComparisonCompat
import SectionConjecture.PartI.PairMeasureSplit
import SectionConjecture.PartI.CyclotomicGalS
import SectionConjecture.Standard.PadicPlace
import SectionConjecture.AbelianVarieties.GoodModelBaseChangeAV
import SectionConjecture.Standard.KummerNaturality
import SectionConjecture.PartI.MetroClassesTateNaturality
import SectionConjecture.PartI.MetroClassesNaturality
import SectionConjecture.PartI.DefectCounting
import SectionConjecture.PartI.SplitNorm
import SectionConjecture.PartI.SplitFactor
import SectionConjecture.PartI.SplittingDescent
import SectionConjecture.Standard.GeometricPi1Generators
import SectionConjecture.PartI.LocalGoodModels
import SectionConjecture.Standard.CoverInvariants
import SectionConjecture.PartI.MetroRed
import SectionConjecture.PartI.MetroTowerRes
import SectionConjecture.Standard.SplitPlaceLocalField
import SectionConjecture.PartI.PointOverBaseChange
import SectionConjecture.PartI.SplitTate
import SectionConjecture.PartI.GammaTopology
import SectionConjecture.PartI.EmbCpLogarithm
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic

/-!
# Theorem 5.1: the proof

The proof of Theorem 5.1 (`metrotower`, `thm:metrotower`, `manuscript/splitglobal.tex`
l.66–75, proof l.559–595) from its lemmas: the setting of `PartI/MetroTower.lean`, the abelian
splitting over `G_{K,S}`, the local field `k = K_v` at `σ₀` with good models (Step 2),
Theorem 4.3 (`SplitLocal.splitnorm`), the comparisons of §5, the measure `μ(d, c)R_ℋ`,
Proposition 4.4 (`splitRank_gamma`), Lemma 5.3 (`kcost`) and Lemma 5.4 (`splitfactor`), combined
by the counting argument `PartI.tendsto_defect_div_pow_atTop`.
-/

noncomputable section

namespace SectionConjecture

open AlgebraicGeometry CategoryTheory Filter TauCeti TauCeti.AlgebraicGeometry
open IsDedekindDomain NumberField
open scoped CategoryTheory.MonObj CategoryTheory.Obj Semidirect Pointwise
open Module (finrank)

variable {K F : Type} [Field K] [Field F] [Algebra K F]

local notation "K̄" => AlgebraicClosure K

open scoped Semidirect in
/-- A subgroup `M ⋊ G` of `Γ` with `M ⊇ T^q` is open. -/
theorem isOpen_gammaSubgroup_of_powSubgroup_le {D : Type} [Group D] [TopologicalSpace D]
    [IsTopologicalGroup D] [CompactSpace D] [TotallyDisconnectedSpace D] {G : Type} [Group G]
    (ρ : G →* ContinuousOut D) (hD : IsTopologicallyFinitelyGenerated D) {M : Subgroup (TopologicalAbelianization D)}
    (hM : IsImageStable ρ M) {q : ℕ} (hq : q ≠ 0)
    (h : powSubgroup (TopologicalAbelianization D) q ≤ M) :
    IsOpen (gammaSubgroup ρ M hM : Set (Gamma ρ)) :=
  have := isTopologicalGroup_gamma ρ hD
  Subgroup.isOpen_mono (H₁ := gammaLevel ρ q) (fun _ hγ ↦ h hγ)
    (isOpen_setOf_left_mem_powSubgroup ρ hD hq)

namespace DeckComparison

variable {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero K] [CharZero F]
  {f : GK K F → Pi1 K F} {p : ℕ} [Fact p.Prime] {𝒞 : CoverTower f p}
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ρ : G →* ContinuousOut (GeomProP K F p)} {s : AbelianSplitting ρ} {χ : G →* ℤ_[p]ˣ}
  [∀ n : ℕ, Finite (Gamma ρ ⧸ gammaLevel ρ (p ^ n))] {hρ : Continuous ρ} {hχ : Continuous χ}
  {hq : ∀ n : ℕ, IsOpen (gammaLevel ρ (p ^ n) : Set (Gamma ρ))}
  {r : Pi1 K F →* OuterPullback ρ} {ιK : Kbar K F ≃ₐ[K] AlgebraicClosure K}

/-- **The translations `a_H`** (draft §5, `eq:diffprod`, splitglobal.tex l.427–432: "for each
`H ∈ ℋ` choose a nonzero `a_H ∈ H`"; work item #1235). There are finitely many elements `a` of
`T = Δ^ab` such that every subgroup of `T/p^n` in `levelSet ℋ n` contains one of them, at every
level `n` at once, and each `a` has infinite order in `Γ` while `a^{p^m} → 1`.

Proof sketch. Take `a_H = θT⁻¹(h_H)` for a nonzero `h_H ∈ H`, for `H ∈ ℋ` and for `H = T`
(`levelSubgroups` uses `insert ⊤ ℋ`; `T ≠ 0` because `g ≥ 2`). By `θ_mk`, `θ n` maps `a_H` mod
`p^n` into the image of `H`. `T_pJ_X` is torsion-free, so `a_H` has infinite order, and `Δ^ab` is
pro-`p`, so `a_H^{p^m} → 1`. -/
theorem exists_translations_mem_levelSet (𝒟 : DeckComparison 𝒞 s χ hρ hχ hq r ιK)
    (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    (hD : IsTopologicallyFinitelyGenerated (GeomProP K F p)) {ℋ : Set (Submodule ℤ_[p] 𝒞.T)}
    (hℋ : ℋ.Finite) (hℋ₀ : ∀ H ∈ ℋ, H ≠ ⊥) :
    ∃ as : List (TopologicalAbelianization (GeomProP K F p)),
      (∀ n, ∀ S ∈ 𝒟.levelSet ℋ n, ∃ a ∈ as, (a : TLevel (GeomProP K F p) (p ^ n)) ∈ S) ∧
      ∀ a ∈ as, (∀ m : ℕ, (SemidirectProduct.inl a : Gamma ρ) ^ p ^ m ≠ 1) ∧
        ∀ U : OpenNormalSubgroup (Gamma ρ), ∃ m : ℕ,
          (SemidirectProduct.inl a : Gamma ρ) ^ p ^ m ∈ U := by
  sorry

end DeckComparison

namespace SplitLocal

open LocalCover

variable {k : Type} [Field k] {X : SmoothProjCurve k} {𝒥 : X.AbelJacobiSystem} {z : X.Point k}
  {O : ValuationSubring k} {𝒢 : GoodModels 𝒥 z O} {Ω : Type} [Field Ω] [Algebra k Ω]
  {V : ValuationSubring Ω} {hV : V.comap (algebraMap k Ω) = O} {p : ℕ} [Fact p.Prime]

/-- **`Z_n` is defined over `k`** (splitlocal.tex l.52–60): the image of `p^b L + p^n T` in
`J[p^n](Ω)` is stable under `Aut(Ω/k)`, when `L` is. -/
theorem map_torsionGalois_subgroupOf_levelSubmodule
    (hL : ∀ σ : Ω ≃ₐ[k] Ω, ∀ t ∈ connected 𝒥 z 𝒢 hV p, galoisTate 𝒥 p σ t ∈ connected 𝒥 z 𝒢 hV p)
    (b n : ℕ) (σ : Ω ≃ₐ[k] Ω) :
    (subgroupOf 𝒥 p (levelSubmodule 𝒥 z 𝒢 hV p b n) n).map (torsionGalois 𝒥 σ (p ^ n)) ≤
      subgroupOf 𝒥 p (levelSubmodule 𝒥 z 𝒢 hV p b n) n := by
  have hlev : ∀ t ∈ levelSubmodule 𝒥 z 𝒢 hV p b n,
      galoisTate 𝒥 p σ t ∈ levelSubmodule 𝒥 z 𝒢 hV p b n := by
    intro t ht
    unfold levelSubmodule at ht ⊢
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp ht
    obtain ⟨l, hl, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
    obtain ⟨u, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hy
    rw [map_add, map_smul, map_smul]
    exact Submodule.add_mem_sup (Submodule.smul_mem_pointwise_smul _ _ _ (hL σ l hl))
      (Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top)
  rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
  exact ⟨galoisTate 𝒥 p σ t, hlev t ht, Subtype.ext rfl⟩

/-- The covers `Z_n` and `C_n` of draft §4 with Abel–Jacobi systems exist at every level, for a
fixed `b` (splitlocal.tex l.13–15 and l.52–60). -/
theorem exists_zQuotient_family [CharZero k] [IsAlgClosed Ω]
    (hL : ∀ σ : Ω ≃ₐ[k] Ω, ∀ t ∈ connected 𝒥 z 𝒢 hV p, galoisTate 𝒥 p σ t ∈ connected 𝒥 z 𝒢 hV p)
    (b : ℕ) :
    ∃ (qZ : ∀ n : ℕ, ZQuotient 𝒥 z 𝒢 Ω hV p b n) (_ : ∀ n : ℕ, (qZ n).curve.AbelJacobiSystem)
      (Cn : ℕ → SmoothProjCurve k) (_ : ∀ n : ℕ, (Cn n).toOver ≅ cover 𝒥 z (p ^ n))
      (_ : ∀ n : ℕ, (Cn n).AbelJacobiSystem), True := by
  have hpn : ∀ n : ℕ, 0 < p ^ n := fun n ↦ pow_pos (Fact.out : p.Prime).pos n
  let qZ : ∀ n : ℕ, ZQuotient 𝒥 z 𝒢 Ω hV p b n := fun n ↦
    (exists_coverQuotient (𝒥 := 𝒥) (z := z) (Ω := Ω) (hpn n) _
      (map_torsionGalois_subgroupOf_levelSubmodule hL b n)).some
  choose Cn hCn using fun n : ℕ ↦ exists_smoothProjCurve (𝒥 := 𝒥) (z := z) (hpn n)
  exact ⟨qZ, fun n ↦ (qZ n).curve.exists_abelJacobiSystem.some, Cn, fun n ↦ (hCn n).some,
    fun n ↦ (Cn n).exists_abelJacobiSystem.some, trivial⟩

end SplitLocal

set_option maxHeartbeats 400000 in
open AbelianVariety in
/-- **Theorem 5.1, growth at every new level** (`thm:metrotower`, splitglobal.tex l.66–75).
Let `K` be a number field, `F/K` the function field of a curve `X` of genus `g ≥ 2`, and `f` a
splitting of the geometrically pro-`p` abelian quotient of `π₁(X)` that is the pro-`p` abelian
section of a local point at every finite place with residue characteristic outside `S₀`. Let
`p > 2g` be a prime outside `S₀`, split completely in `K`, with good reduction of `X` and
positive `p`-rank of the reduction of `J_X` at every place over `p`. Let `ℋ` be a finite
`G_K`-stable set of nonzero closed submodules of `T = T_p J_X`, `F_n` the factor of `J_n` cut out
by the retained characters, `σ₀` a place over `p` and `f` the `p`-rank of `J_X` there. Then
`p^{-fn} δ_p(F_n/K) → +∞`.

`Fn n` with `a n` and `i n` is the factor `F_n`, the image of the retained endomorphism; its
existence is #582. The conclusion includes the existence of origin charts and local logarithms
for the defect; by `defect_eq_of_chart` the limit then holds for any choice. -/
theorem metrotower [NumberField K] (hF : IsCurveFunctionField K F)
    (f : GK K F → Pi1 K F) (hcont : Continuous f) (hres : ∀ g, pi1Res K F (f g) = g)
    (p : ℕ) [Fact p.Prime] (hab : ∀ g h n, f (g * h) * (f g * f h)⁻¹ ∈ abelianLevel K F p n)
    (𝒞 : CoverTower f p)
    (S₀ : Finset Nat.Primes)
    (hloc : ∀ w : HeightOneSpectrum (𝓞 K), (∀ q ∈ S₀, ((q : ℕ) : 𝓞 K) ∉ w.asIdeal) →
      ∃ z : SAV.spec K (w.adicCompletion K) ⟶ 𝒞.X.toOver, ∀ n,
        ∃ z' : SAV.spec K (w.adicCompletion K) ⟶ (𝒞.C n).toOver, z' ≫ 𝒞.π n = z)
    (hg : 2 ≤ genus K F) (hpg : 2 * genus K F < p) (hpS₀ : ∀ q ∈ S₀, (q : ℕ) ≠ p)
    (hsplit : ∀ σ : K →+* ℂ_[p], Set.range σ ⊆ Set.range (algebraMap ℚ_[p] ℂ_[p]))
    (hgood : ∀ σ : K →+* ℂ_[p], 𝒞.X.HasGoodReduction (placeSubring p σ))
    (hrank : ∀ σ : K →+* ℂ_[p], 0 < (ofTC 𝒞.𝒥X.J).reductionPRank (placeSubring p σ) p)
    (ℋ : Set (Submodule ℤ_[p] 𝒞.T)) (hℋ : ℋ.Finite) (hℋ₀ : ∀ H ∈ ℋ, H ≠ ⊥)
    (hℋc : ∀ H ∈ ℋ, IsClosed (H : Set 𝒞.T))
    (hℋG : ∀ g, ∀ H ∈ ℋ, H.map (Standard.integralTateRep (ofTC 𝒞.𝒥X.J) p g) ∈ ℋ)
    (σ₀ : K →+* ℂ_[p])
    (Fn : ℕ → AbelianVariety K) (a : ∀ n, (𝒞.𝒥 n).J ⟶ Fn n) (i : ∀ n, Fn n ⟶ (𝒞.𝒥 n).J)
    (ha : ∀ n, AlgebraicGeometry.Surjective (Hom.toOverHom (a n)).left)
    (hi : ∀ n, IsClosedImmersion (Hom.toOverHom (i n)).left)
    (hai : ∀ n, Hom.baseChange (a n ≫ i n) K̄ = End.toHom (𝒞.retainedEnd ℋ n)) :
    ∃ (O : ∀ n, AV.OriginChart (ofTC (Fn n)))
      (u : ∀ n, ∀ σ : K →+* ℂ_[p], (O n).Logarithm (EmbCp p σ)),
      Tendsto (fun n ↦ (defect p (ofTC (Fn n)) (O n) (u n) : ℝ) /
        (p : ℝ) ^ ((ofTC 𝒞.𝒥X.J).reductionPRank (placeSubring p σ₀) p * n)) atTop atTop := by
  classical
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  -- Given once: the search for this instance is slow.
  have : Module.IsTorsionFree K (Kbar K F) := DivisionSemiring.to_moduleIsTorsionFree
  -- Step 0: the global setting.
  have hobt1 := exists_goodReductionSet 𝒞.X (Kbar K F) p S₀
  obtain ⟨S, hSfin, hpS, hS₀, hgoodS⟩ := hobt1
  obtain ⟨S, rfl⟩ : ∃ S' : Finset ℕ, (S' : Set ℕ) = S := ⟨hSfin.toFinset, hSfin.coe_toFinset⟩
  have hfg : IsTopologicallyFinitelyGenerated (pi1Res K F).ker := by
    have hobt2 := Standard.exists_finite_topologicalClosure_closure_eq_ker hF
    obtain ⟨S', hS', hSΔ⟩ := hobt2
    have hsub : S' ⊆ (pi1Res K F).ker := fun x hx ↦ by
      rw [← hSΔ]; exact Subgroup.le_topologicalClosure _ (Subgroup.subset_closure hx)
    refine (hS'.preimage Subtype.val_injective.injOn).isTopologicallyFinitelyGenerated ?_
    rw [eq_top_iff]
    intro x _
    have himg : Subtype.val '' ((Subgroup.closure
        (Subtype.val ⁻¹' S' : Set (pi1Res K F).ker) : Subgroup _) : Set (pi1Res K F).ker) =
        (Subgroup.closure S' : Set (Pi1 K F)) := by
      rw [← Subgroup.coe_subtype, ← Subgroup.coe_map, MonoidHom.map_closure]
      congr 2
      apply Set.image_preimage_eq_of_subset
      intro y hy
      exact ⟨⟨y, hsub hy⟩, rfl⟩
    rw [← SetLike.mem_coe, Subgroup.topologicalClosure_coe,
      Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, Set.mem_preimage]
    erw [himg]
    rw [← Subgroup.topologicalClosure_coe, hSΔ]
    exact x.2
  have hker := ramKernel_le_ker_outerGK hF p hfg 𝒞.X 𝒞.ηX 𝒞.flat_ηX 𝒞.mono_ηX _ hpS hgoodS
  let ρ := outerGalS hF p (S : Set ℕ) hker
  have hobt3 := exists_abelianSplitting hF f hcont hres p hab 𝒞 S₀ hloc hg _ hpS hS₀ hgoodS
    hker
  obtain ⟨s, hs⟩ := hobt3
  let χ := cyclotomicGalS K (Kbar K F) p (S : Set ℕ) hpS
  have hπ : ρ.comp ((galSHom (K := K) (F := F) S).comp (pi1Res K F)) = outerPi1 K F p :=
    outerGalS_comp hF p _ hker
  have hcyc : ∀ g, χ (galSHom (K := K) (F := F) S g) =
      cyclotomicCharacter (Kbar K F) p g.toRingEquiv :=
    cyclotomicGalS_mk K (Kbar K F) p _ hpS
  have hρc : Continuous ρ := continuous_outerGalS hF p _ hker
  have hχc : Continuous χ := continuous_cyclotomicGalS K (Kbar K F) p _ hpS
  -- Step 1: the local field and the local point.
  let k := Standard.localField p σ₀
  let ιk : Kbar K F →ₐ[K] AlgebraicClosure k :=
    haveI : Module.IsTorsionFree K (AlgebraicClosure k) := DivisionSemiring.to_moduleIsTorsionFree
    IsAlgClosed.lift
  let ιv : ∀ σ : K →+* ℂ_[p], Kbar K F →ₐ[K] AlgebraicClosure (Standard.localField p σ) :=
    fun σ ↦ haveI : Module.IsTorsionFree K (AlgebraicClosure (Standard.localField p σ)) :=
      DivisionSemiring.to_moduleIsTorsionFree
    IsAlgClosed.lift
  let ιG := localGalHom S k ιk
  have hιGc : Continuous ιG := continuous_localGalHom S k ιk
  have hw : ∀ q ∈ S₀, ((q : ℕ) : 𝓞 K) ∉ (Standard.cpPlace σ₀).asIdeal := fun q hq ↦
    Standard.natCast_notMem_cpPlace σ₀ fun hdvd ↦
      hpS₀ q hq ((Nat.prime_dvd_prime_iff_eq (Fact.out) q.2).mp hdvd).symm
  have hobt4 := hloc _ hw
  obtain ⟨z₀, hz₀⟩ := hobt4
  -- The `K_w`-point gives a `k`-point of `X_k`, compatibly with `C_n → X`.
  obtain ⟨z, hz⟩ : ∃ z : (𝒞.X.baseChangeCurve k).Point k, ∀ n,
      ∃ z' : ((𝒞.C n).baseChangeCurve k).Point k,
        z' ≫ (baseChangeOver k k).map ((baseChangeOver K k).map (𝒞.π n)) = z := by
    refine ⟨pointOverBaseChange (Standard.adicCompletionToLocalField σ₀) z₀, fun n ↦ ?_⟩
    obtain ⟨z', hz'⟩ := hz₀ n
    exact ⟨pointOverBaseChange (Standard.adicCompletionToLocalField σ₀) z', by
      rw [pointOverBaseChange_comp, hz']⟩
  -- Step 2: good models over `k`.
  let Ok := placeSubring p (algebraMap k ℂ_[p])
  -- `k = K_v` is `ℚ_p`, by `hsplit` (#1124).
  have : IsDiscreteValuationRing Ok :=
    Standard.isDiscreteValuationRing_placeSubring_localField (hsplit σ₀)
  have hOK : Ok.comap (algebraMap K k) = placeSubring p σ₀ := by
    show (placeSubring p (algebraMap k ℂ_[p])).comap (algebraMap K k) = _
    rw [SAVGoodModel.placeSubring_comap]
    rfl
  have hXk : (𝒞.X.baseChangeCurve k).HasGoodReduction Ok :=
    SAVGoodModel.curve_hasGoodReduction_baseChange (hgood σ₀) hOK
  have hobt5 := LocalCover.exists_goodModels (𝒥 := 𝒞.𝒥X.baseChange k) (z := z) hXk
  obtain ⟨𝒢⟩ := hobt5
  have hκ : (SAVGoodModel.residueFieldMap (algebraMap K k) hOK).IsIntegral :=
    Standard.isIntegral_residueFieldMap_localField (hsplit σ₀)
  have hfeq : (ofTC 𝒞.𝒥X.J).reductionPRank (placeSubring p σ₀) p = 𝒢.jac.pRank p :=
    SAVGoodModel.jacobian_reductionPRank_eq 𝒞.𝒥X hOK hκ (hrank σ₀) 𝒢.jac
  rw [hfeq]
  have hf : 0 < 𝒢.jac.pRank p := hfeq ▸ hrank σ₀
  -- Step 3: `W'` from Theorem 4.3.
  have hdim : (ofTC (𝒞.𝒥X.baseChange k).J).dimNat = genus K F := by
    rw [SAVGoodModel.dimNat_baseChange_jacobian]
    exact Standard.dimNat_jacobian_eq_genus hF 𝒞.X 𝒞.ηX ⟨𝒞.flat_ηX, 𝒞.mono_ηX⟩ 𝒞.𝒥X
  have hk : ∀ x : k, x ≠ 0 → ∃ m : ℤ, ‖algebraMap k ℂ_[p] x‖ = (p : ℝ) ^ m :=
    fun x hx ↦ Standard.exists_norm_localField_eq_zpow (hsplit σ₀) x hx
  have hobtW := SplitLocal.splitnorm p (𝒞.𝒥X.baseChange k) z hk (hdim ▸ hg) (hdim ▸ hpg) 𝒢 hf
  obtain ⟨W', hW'L, hW'G, hW'card, hnorm⟩ := hobtW
  -- Step 4: the comparisons.
  have hD : IsTopologicallyFinitelyGenerated (GeomProP K F p) :=
    isTopologicallyFinitelyGenerated_geomProP (K := K) (F := F) (p := p) hfg
  have hq : ∀ n : ℕ, IsOpen (gammaLevel ρ (p ^ n) : Set (Gamma ρ)) := fun n ↦
    isOpen_setOf_left_mem_powSubgroup ρ hD (pow_ne_zero n (Fact.out : p.Prime).ne_zero)
  have : ∀ n : ℕ, Finite (Gamma ρ ⧸ gammaLevel ρ (p ^ n)) := fun n ↦
    finite_quotient_gamma ρ hD hρc _ (hq n)
  let ιK : Kbar K F ≃ₐ[K] K̄ := IsAlgClosure.equiv K (Kbar K F) K̄
  have hobtD := exists_deckComparison_localLevelComparison 𝒞 s χ hF hcont hres hab (galSHom S) hπ
    hs hcyc hρc hχc hq ιK ιk ιG rfl hιGc hz 𝒢 (LocalCover.comap_padicComplexInt p) W' hW'L
    (fun σ t ht ↦ SplitLocal.galoisTate_mem_connected_padic p 𝒢 σ ht) hW'G
  obtain ⟨𝒟, L, W, hL, hW, hWL, hloc'⟩ := hobtD
  -- Step 5: the measure `μ' = μ(d, c) R_ℋ`.
  have : IsTopologicalGroup (Gamma ρ) := isTopologicalGroup_gamma ρ hD
  have : CompactSpace (Gamma ρ) := compactSpace_gamma ρ hρc
  have : ∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup) := fun U ↦
    finite_quotient_gamma ρ hD hρc _ U.isOpen'
  have : TotallyDisconnectedSpace (Gamma ρ) := totallyDisconnectedSpace_gamma ρ hD
  -- The translations `a_H` of `eq:diffprod`.
  have hobtAs := 𝒟.exists_translations_mem_levelSet hF hg hD hℋ hℋ₀
  obtain ⟨as, hasK, hasP⟩ := hobtAs
  have hkK : IntermediateField.adjoin ℚ_[p] (Set.range (algebraMap K k)) = ⊤ :=
    Standard.adjoin_range_algebraMap_localField σ₀
  have : ∀ U : OpenNormalSubgroup (Gamma (ρ.comp ιG)), Finite (Gamma (ρ.comp ιG) ⧸ U.toSubgroup) :=
    fun U ↦ finite_quotient_gamma (ρ.comp ιG) hD (hρc.comp hιGc) _ U.isOpen'
  have hpodd : Odd p := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have hobt6 := exists_pairMeasure_mul_diffProd_ne_zero S p k ιk s χ
    hF hg hpodd (Finset.mem_coe.mp hpS) hρc hχc hπ hcyc hkK as hasP
  obtain ⟨c, d, tr, hμne⟩ := hobt6
  let c' := ContinuousCohomology.map (ContinuousMonoidHom.id _)
    (rightMul p s χ (diffProd ρ p as)) 2 c
  let μ' := pairMeasure S p k ιk s χ tr d c'
  have hμ' : μ' ≠ 0 := by
    change pairMeasure S p k ιk s χ tr d c' ≠ 0
    rw [pairMeasure_rightMul]; exact hμne
  have hμP : IsPairingMeasure ιG hιGc p s χ tr d c' μ' := isPairingMeasure_pairMeasure S p k ιk s χ tr d c'
  -- Step 6: Proposition 4.4 for `(L, W, μ')`.
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hqv : ∀ n : ℕ, IsOpen (gammaLevel (ρ.comp ιG) (p ^ n) : Set (Gamma (ρ.comp ιG))) :=
    fun n ↦ isOpen_setOf_left_mem_powSubgroup (ρ.comp ιG) hD (pow_ne_zero n hp0)
  have hHo : ∀ b n : ℕ, IsOpen (localLevel (ρ.comp ιG) p hL b n : Set (Gamma (ρ.comp ιG))) :=
    fun b n ↦ isOpen_gammaSubgroup_of_powSubgroup_le (ρ.comp ιG) hD _ (pow_ne_zero n hp0)
      (powSubgroup_le_bnSubgroup L b n)
  have hWo : ∀ b n : ℕ, IsOpen (gammaSubgroup (ρ.comp ιG) (bnwSubgroup p L W b n)
      (isImageStable_bnwSubgroup hL hW b n) : Set (Gamma (ρ.comp ιG))) :=
    fun b n ↦ isOpen_gammaSubgroup_of_powSubgroup_le (ρ.comp ιG) hD _ (pow_ne_zero n hp0)
      ((powSubgroup_le_bnSubgroup L b n).trans (bnSubgroup_le_bnwSubgroup L W b n))
  have : ∀ n : ℕ, Finite (Gamma (ρ.comp ιG) ⧸ gammaLevel (ρ.comp ιG) (p ^ n)) := fun n ↦
    finite_quotient_gamma (ρ.comp ιG) hD (hρc.comp hιGc) _ (hqv n)
  have : ∀ b n : ℕ, Finite (Gamma (ρ.comp ιG) ⧸ localLevel (ρ.comp ιG) p hL b n) := fun b n ↦
    finite_quotient_gamma (ρ.comp ιG) hD (hρc.comp hιGc) _ (hHo b n)
  have : ∀ b n : ℕ, Finite (Gamma (ρ.comp ιG) ⧸ gammaSubgroup (ρ.comp ιG)
      (bnwSubgroup p L W b n) (isImageStable_bnwSubgroup hL hW b n)) := fun b n ↦
    finite_quotient_gamma (ρ.comp ιG) hD (hρc.comp hιGc) _ (hWo b n)
  -- Choices of `Z_n`, `C_n` and of their Jacobians, for every `b`.
  have hfam : ∀ b : ℕ, ∃ (qZ : ∀ n : ℕ, SplitLocal.ZQuotient (𝒞.𝒥X.baseChange k) z 𝒢 ℂ_[p]
        (LocalCover.comap_padicComplexInt p) p b n)
      (_ : ∀ n : ℕ, (qZ n).curve.AbelJacobiSystem) (Cn : ℕ → SmoothProjCurve k)
      (_ : ∀ n : ℕ, (Cn n).toOver ≅ LocalCover.cover (𝒞.𝒥X.baseChange k) z (p ^ n))
      (_ : ∀ n : ℕ, (Cn n).AbelJacobiSystem), True :=
    fun b ↦ SplitLocal.exists_zQuotient_family (𝒥 := 𝒞.𝒥X.baseChange k) (z := z) (𝒢 := 𝒢)
      (hV := LocalCover.comap_padicComplexInt p)
      (fun σ t ht ↦ SplitLocal.galoisTate_mem_connected_padic p 𝒢 σ ht) b
  have hobt7 := hfam 1
  obtain ⟨qZ₁, 𝒥Z₁, Cn₁, isoC₁, 𝒥C₁, -⟩ := hobt7
  have hobt8 := hloc' 1 qZ₁ 𝒥Z₁ Cn₁ isoC₁ 𝒥C₁ hqv (hHo 1)
  obtain ⟨ℒ₁, -⟩ := hobt8
  -- `T_pJ(ℂ_p)` is free of rank `2g`, and its connected part `L'` is saturated of rank `2g − f`.
  have : Module.Free ℤ_[p] (SplitLocal.tate (𝒞.𝒥X.baseChange k) ℂ_[p] p) :=
    SplitLocal.free_tate (𝒥 := 𝒞.𝒥X.baseChange k) (Ω := ℂ_[p]) (p := p)
  have : Module.Finite ℤ_[p] (SplitLocal.tate (𝒞.𝒥X.baseChange k) ℂ_[p] p) :=
    SplitLocal.finite_tate (𝒥 := 𝒞.𝒥X.baseChange k) (Ω := ℂ_[p]) (p := p)
  have : Module.IsTorsionFree ℤ_[p] (SplitLocal.tate (𝒞.𝒥X.baseChange k) ℂ_[p] p ⧸
      SplitLocal.connected (𝒞.𝒥X.baseChange k) z 𝒢 (LocalCover.comap_padicComplexInt p) p) :=
    SplitLocal.isTorsionFree_quotient_connected (𝒥 := 𝒞.𝒥X.baseChange k) (p := p) (z := z)
      (𝒢 := 𝒢) (hV := LocalCover.comap_padicComplexInt p)
  have hfr : finrank ℤ_[p] (SplitLocal.tate (𝒞.𝒥X.baseChange k) ℂ_[p] p ⧸
      SplitLocal.connected (𝒞.𝒥X.baseChange k) z 𝒢 (LocalCover.comap_padicComplexInt p) p) =
      𝒢.jac.pRank p :=
    SplitLocal.finrank_quotient_connected (𝒥 := 𝒞.𝒥X.baseChange k) (p := p) (z := z)
      (𝒢 := 𝒢) (hV := LocalCover.comap_padicComplexInt p)
  -- The residue field of `Ok` has `p` elements.
  have : CharP (IsLocalRing.ResidueField Ok) p := by
    have hcard := Standard.natCard_residueField_placeSubring
      (Standard.range_algebraMap_localField_subset (hsplit σ₀))
    have : Finite (IsLocalRing.ResidueField Ok) :=
      Nat.finite_of_card_ne_zero (hcard.trans_ne (Fact.out : p.Prime).ne_zero)
    have := Fintype.ofFinite (IsLocalRing.ResidueField Ok)
    exact charP_of_card_eq_prime (Nat.card_eq_fintype_card.symm.trans hcard)
  have hfg' : 𝒢.jac.pRank p ≤ genus K F := hdim ▸ Standard.pRank_le_dimNat 𝒢.jac (p := p)
  have hr : finrank ℤ_[p] (SplitLocal.connected (𝒞.𝒥X.baseChange k) z 𝒢
      (LocalCover.comap_padicComplexInt p) p) = (2 * genus K F - 𝒢.jac.pRank p - 1) + 1 := by
    rw [SplitLocal.finrank_connected (𝒥 := 𝒞.𝒥X.baseChange k) (p := p) (z := z) (𝒢 := 𝒢)
      (hV := LocalCover.comap_padicComplexInt p), hdim]
    omega
  -- `W' ⊄ pL'`: otherwise `W' / (W' ∩ pL')` would be trivial, not of order `p^f`.
  have hW'p : ¬ W' ≤ (p : ℤ_[p]) • SplitLocal.connected (𝒞.𝒥X.baseChange k) z 𝒢
      (LocalCover.comap_padicComplexInt p) p := by
    intro hle
    have htop : ((p : ℤ_[p]) • SplitLocal.connected (𝒞.𝒥X.baseChange k) z 𝒢
        (LocalCover.comap_padicComplexInt p) p).comap W'.subtype = ⊤ :=
      eq_top_iff.mpr fun w _ ↦ hle w.2
    rw [htop] at hW'card
    rw [Nat.card_unique] at hW'card
    exact (Nat.one_lt_pow hf.ne' (Fact.out : p.Prime).one_lt).ne hW'card
  have hobt9 := splitRank_gamma hιGc p s χ hq hL hW hWL ℒ₁.θ ℒ₁.mem_L
    ℒ₁.mem_W hr hfr hf hW'p μ' hμ'
  obtain ⟨b₀, c₀, hb₀, hc₀, hL3⟩ := hobt9
  -- Step 7: the counting argument (F0), for any charts and logarithms.
  let O : ∀ n, AV.OriginChart (ofTC (Fn n)) := fun n ↦ (AV.originChart_nonempty _).some
  have hlog : ∀ n, ∀ σ : K →+* ℂ_[p], Nonempty ((O n).Logarithm (EmbCp p σ)) :=
    fun n σ ↦ EmbCp.exists_logarithm σ (O n)
  let u : ∀ n, ∀ σ : K →+* ℂ_[p], (O n).Logarithm (EmbCp p σ) := fun n σ ↦ (hlog n σ).some
  refine ⟨O, u, ?_⟩
  refine PartI.tendsto_defect_div_pow_atTop (c := 2 * genus K F - 𝒢.jac.pRank p - 1 + 1)
    (Fact.out : p.Prime).one_lt (by omega) hf hc₀ ?_
  -- The level estimate (l.559–595).
  have : CompactSpace (OuterPullback ρ) := OuterPullback.compactSpace ρ hD hρc
  have : T2Space (OuterPullback ρ) := OuterPullback.t2Space ρ hD
  have : TotallyDisconnectedSpace (OuterPullback ρ) := OuterPullback.totallyDisconnectedSpace ρ hD
  have : CompactSpace (OuterPullback (ρ.comp ιG)) :=
    OuterPullback.compactSpace (ρ.comp ιG) hD (hρc.comp hιGc)
  have : T2Space (OuterPullback (ρ.comp ιG)) := OuterPullback.t2Space (ρ.comp ιG) hD
  have : TotallyDisconnectedSpace (OuterPullback (ρ.comp ιG)) :=
    OuterPullback.totallyDisconnectedSpace (ρ.comp ιG) hD
  have hπc : Continuous (galSHom (K := K) (F := F) S) :=
    (Standard.galSMk (K := K) (Kb := Kbar K F) (S : Set ℕ)).continuous_toFun
  have hπs : Function.Surjective (galSHom (K := K) (F := F) S) := QuotientGroup.mk'_surjective _
  have hπS : ∀ τ ∈ PartI.ramKernel K (Kbar K F) (S : Set ℕ), galSHom (K := K) (F := F) S τ = 1 :=
    fun τ hτ ↦ (QuotientGroup.eq_one_iff τ).mpr hτ
  filter_upwards [eventually_ge_atTop (max b₀ 1)] with b hb
  have hobt10 := hnorm b (PartI.IntegralMeasure.padicOrder μ' hμ' + 𝒢.jac.pRank p + 2)
    (le_of_max_le_right hb) (by omega)
  obtain ⟨C, n₀, hCn⟩ := hobt10
  refine ⟨(C : ℝ), ?_⟩
  filter_upwards [eventually_ge_atTop (max n₀ (b + 1))] with n hn
  have hbn : b < n := le_of_max_le_right hn
  have hobt11 := hfam b
  obtain ⟨qZ, 𝒥Z, Cn, isoC, 𝒥C, -⟩ := hobt11
  have hobt12 := hloc' b qZ 𝒥Z Cn isoC 𝒥C hqv (hHo b)
  obtain ⟨ℒ, hcomp⟩ := hobt12
  have hobt13 := hL3 b n (le_of_max_le_left hb) hbn
  obtain ⟨τ, Ln, hτ, hLn, hl⟩ := hobt13
  have hobt14 := splitfactor p s χ (galSHom S) ιk hF hg hρc hχc hπ hcyc ιG rfl hιGc
    hL hW hWL (le_of_max_le_right hb) hbn.le (hHo b n) _ τ hτ d tr
  obtain ⟨lam, hlam1, hlam2⟩ := hobt14
  have hobt15 := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (hq n)
    (gammaLevel ρ (p ^ n)).one_mem
  obtain ⟨U, hU⟩ := hobt15
  have hU' : U.toSubgroup ≤ gammaLevel ρ (p ^ n) := fun x hx ↦ hU hx
  have hobt16 := 𝒟.toLevelComparison.exists_linearMap_isTateClass hF hg hres hπc n U hU' as c
  obtain ⟨Φ, hΦ⟩ := hobt16
  have hobt17 := kcost hF hg hres hπc hπs S hπS 𝒟 ℋ hℋG Fn a i hai n U hU' as
    (hasK n) c Φ hΦ ιv σ₀ (O n) (u n)
  obtain ⟨Nn, hNn, hNtf, hdef⟩ := hobt17
  have hobt18 := exists_addEquiv_levelEdgeSystem (ℒ.galoisZ n) (ℒ.castZ n)
    (ℒ.existsUnique_isTateClass n).2
  obtain ⟨E, hE⟩ := hobt18
  have hobt19 := hCn n (le_of_max_le_left hn) (qZ n) (𝒥Z n) (Cn n) (isoC n) (𝒥C n)
  obtain ⟨S', hS'card, hS'⟩ := hobt19
  have hcard : Nat.card (SplitLocal.wImage 𝒢 (LocalCover.comap_padicComplexInt p) p b n W') =
      p ^ 𝒢.jac.pRank p := by
    rw [SplitLocal.card_wImage (le_of_max_le_right hb) hbn.le W' hW'L, hW'card]
  refine PartI.defect_lower_bound_of_smul_mem (Ln ∘ₗ (gammaNewLayer ρ p n).subtype)
    (PartI.modPReduction p _) Nn (Submodule.span ℤ_[p] ((fun t ↦ lam (E (Standard.kummer
      (ofTC (𝒥Z n).J) k p (AbelianVariety.pointHom (SplitLocal.imageIncl (qZ n) (𝒥Z n) W') k t))))
        '' (S' : Set _))) (s := PartI.IntegralMeasure.padicOrder μ' hμ' + 𝒢.jac.pRank p) ?_ ?_ ?_ ?_
  · exact_mod_cast hdef
  · have h := PartI.reductionSpan_comp_subtype ((PartI.modPReduction p _).comp Ln)
      (gammaNewLayer ρ p n)
    exact hl.trans_eq
      (congrArg (fun N : Submodule (ZMod p) _ ↦ (finrank (ZMod p) N : ℝ)) h.symm)
  · have h2 := Nat.cast_le (α := ℝ) |>.mpr ((finrank_span_image_finset_le (p := p) S'
      (fun t ↦ lam (E (Standard.kummer (ofTC (𝒥Z n).J) k p
        (AbelianVariety.pointHom (SplitLocal.imageIncl (qZ n) (𝒥Z n) W') k t))))).trans hS'card)
    refine h2.trans (le_of_eq ?_)
    push_cast
    ring
  · intro x hx
    have h := pow_smul_Ln_mem hF hg ℒ 𝒟.toLevelComparison ιk hcomp (galSHom S) hπc rfl n U hU' as
      c (fun m x hm h ↦ eq_zero_of_nsmul_eq_zero_of_free (p := p) m x hm h) lam τ μ'
      (fun z hz y hy ↦ hlam1 c' μ' hμP U hU' z hz y hy) hlam2 Ln (fun z ↦ hLn U hU' z) E hE hcard
      S' hS' x (hΦ x) ((hNn x).mp hx)
    exact h

end SectionConjecture
