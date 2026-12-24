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

/-!
# Theorem 5.1 from its lemmas (F1, draft)

Work in progress: the assembly of `metrotower` (#719).
-/

noncomputable section

namespace SectionConjecture

open AlgebraicGeometry CategoryTheory Filter TauCeti TauCeti.AlgebraicGeometry
open IsDedekindDomain NumberField
open scoped CategoryTheory.MonObj CategoryTheory.Obj Semidirect

variable {K F : Type} [Field K] [Field F] [Algebra K F]

local notation "K̄" => AlgebraicClosure K

open AbelianVariety in
theorem metrotower' [NumberField K] (hF : IsCurveFunctionField K F)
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
  -- Step 0: the global setting.
  obtain ⟨S, hSfin, hpS, hS₀, hgoodS⟩ := exists_goodReductionSet 𝒞.X (Kbar K F) p S₀
  obtain ⟨S, rfl⟩ : ∃ S' : Finset ℕ, (S' : Set ℕ) = S := ⟨hSfin.toFinset, hSfin.coe_toFinset⟩
  have hfg : IsTopologicallyFinitelyGenerated (pi1Res K F).ker := by
    obtain ⟨S', hS', hSΔ⟩ := Standard.exists_finite_topologicalClosure_closure_eq_ker hF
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
  set ρ := outerGalS hF p (S : Set ℕ) hker with hρ_def
  obtain ⟨s, hs⟩ := exists_abelianSplitting hF f hcont hres p hab 𝒞 S₀ hloc hg _ hpS hS₀ hgoodS
    hker
  set χ := cyclotomicGalS K (Kbar K F) p (S : Set ℕ) hpS with hχ_def
  have hπ : ρ.comp ((galSHom (K := K) (F := F) S).comp (pi1Res K F)) = outerPi1 K F p :=
    outerGalS_comp hF p _ hker
  have hcyc : ∀ g, χ (galSHom (K := K) (F := F) S g) =
      cyclotomicCharacter (Kbar K F) p g.toRingEquiv :=
    cyclotomicGalS_mk K (Kbar K F) p _ hpS
  have hρc : Continuous ρ := continuous_outerGalS hF p _ hker
  have hχc : Continuous χ := continuous_cyclotomicGalS K (Kbar K F) p _ hpS
  -- Step 1: the local field and the local point.
  set k := Standard.localField p σ₀ with hk_def
  let ιk : Kbar K F →ₐ[K] AlgebraicClosure k := IsAlgClosed.lift
  set ιG := localGalHom S k ιk with hιG_def
  have hιGc : Continuous ιG := continuous_localGalHom S k ιk
  have hw : ∀ q ∈ S₀, ((q : ℕ) : 𝓞 K) ∉ (Standard.cpPlace σ₀).asIdeal := fun q hq ↦
    Standard.natCast_notMem_cpPlace σ₀ fun hdvd ↦
      hpS₀ q hq ((Nat.prime_dvd_prime_iff_eq (Fact.out) q.2).mp hdvd).symm
  obtain ⟨z₀, hz₀⟩ := hloc _ hw
  -- GAP (item 8): a `K`-point over `K_w` gives a `k`-point of `X_k`, compatibly with `C_n → X`.
  obtain ⟨z, hz⟩ : ∃ z : (𝒞.X.baseChangeCurve k).Point k, ∀ n,
      ∃ z' : ((𝒞.C n).baseChangeCurve k).Point k,
        z' ≫ (baseChangeOver k k).map ((baseChangeOver K k).map (𝒞.π n)) = z := by
    sorry
  -- Step 2: good models over `k`.
  set Ok := placeSubring p (algebraMap k ℂ_[p]) with hOk_def
  -- GAP: `k = K_v` is a finite extension of `ℚ_p` (here `ℚ_p` itself, by `hsplit`).
  have : IsDiscreteValuationRing Ok := by
    sorry
  have hOK : Ok.comap (algebraMap K k) = placeSubring p σ₀ := by
    rw [hOk_def, SAVGoodModel.placeSubring_comap]
    rfl
  have hXk : (𝒞.X.baseChangeCurve k).HasGoodReduction Ok :=
    SAVGoodModel.curve_hasGoodReduction_baseChange (hgood σ₀) hOK
  obtain ⟨𝒢⟩ := LocalCover.exists_goodModels (𝒥 := 𝒞.𝒥X.baseChange k) (z := z) hXk
  have hκ : (SAVGoodModel.residueFieldMap (algebraMap K k) hOK).IsIntegral := by
    sorry
  have hfeq : (ofTC 𝒞.𝒥X.J).reductionPRank (placeSubring p σ₀) p = 𝒢.jac.pRank p :=
    SAVGoodModel.jacobian_reductionPRank_eq 𝒞.𝒥X hOK hκ (hrank σ₀) 𝒢.jac
  rw [hfeq]
  have hf : 0 < 𝒢.jac.pRank p := hfeq ▸ hrank σ₀
  -- Step 3: `W'` from Theorem 4.3.
  have hdim : (ofTC (𝒞.𝒥X.baseChange k).J).dimNat = genus K F := by
    rw [SAVGoodModel.dimNat_baseChange_jacobian]
    exact Standard.dimNat_jacobian_eq_genus hF 𝒞.X 𝒞.ηX ⟨𝒞.flat_ηX, 𝒞.mono_ηX⟩ 𝒞.𝒥X
  -- GAP: the absolute values of `k^×` are powers of `p` (`k = ℚ_p` by `hsplit`).
  have hk : ∀ x : k, x ≠ 0 → ∃ m : ℤ, ‖algebraMap k ℂ_[p] x‖ = (p : ℝ) ^ m := by
    sorry
  obtain ⟨W', hW'L, hW'G, hW'card, hnorm⟩ :=
    SplitLocal.splitnorm p (𝒞.𝒥X.baseChange k) z hk (hdim ▸ hg) (hdim ▸ hpg) 𝒢 hf
  -- Step 4: the comparisons.
  have hD : IsTopologicallyFinitelyGenerated (GeomProP K F p) :=
    isTopologicallyFinitelyGenerated_geomProP (K := K) (F := F) (p := p) hfg
  have hq : ∀ n : ℕ, IsOpen (gammaLevel ρ (p ^ n) : Set (Gamma ρ)) := fun n ↦
    isOpen_setOf_left_mem_powSubgroup ρ hD (pow_ne_zero n (Fact.out : p.Prime).ne_zero)
  have : ∀ n : ℕ, Finite (Gamma ρ ⧸ gammaLevel ρ (p ^ n)) := fun n ↦
    finite_quotient_gamma ρ hD hρc _ (hq n)
  let ιK : Kbar K F ≃ₐ[K] K̄ := IsAlgClosure.equiv K (Kbar K F) K̄
  obtain ⟨𝒟, L, W, hL, hW, hWL, hloc'⟩ :=
    exists_deckComparison_localLevelComparison 𝒞 s χ hF hcont hres hab (galSHom S) hπ hs hcyc
      hρc hχc hq ιK ιk ιG rfl hιGc hz 𝒢 (LocalCover.comap_padicComplexInt p) W' hW'L
      (fun σ t ht ↦ SplitLocal.galoisTate_mem_connected_padic p 𝒢 σ ht) hW'G
  sorry

end SectionConjecture
