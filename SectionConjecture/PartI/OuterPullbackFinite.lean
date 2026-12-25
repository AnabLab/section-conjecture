import SectionConjecture.PartI.SplitFactor
import SectionConjecture.PartI.Approximation
import SectionConjecture.Foundations.CohomologicalDimensionExtension
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex
import TauCeti.RepresentationTheory.Homological.ContCohomology.Coinduced.FiniteIndex
import TauCeti.RepresentationTheory.Homological.ContCohomology.Shapiro.AllDegrees
import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.ClosedSubgroup

/-!
# Finite `p`-primary cohomology of the arithmetic fundamental groups

The hypothesis of `lem:approx` for the groups `Π = Δ ⋊ G_{K,S}` and `Π_v = Δ ⋊ G_k` of draft §5
(splitglobal.tex l.289–295): on every open subgroup, cohomology with finite discrete `p`-primary
coefficients is finite in every degree and vanishes above degree four
(`hasFinitePCohomology_outerPullback_galS`, `hasFinitePCohomology_outerPullback_local`).

Both follow from `hasFinitePCohomology_of_normal`, for a profinite group `G` with a closed normal
subgroup `N`:

* **Finiteness.** By Shapiro's lemma `Hⁱ(U, M) ≅ Hⁱ(G, Coind_U^G M)` for an open subgroup `U`,
  and `Coind_U^G M` is finite and killed by the exponent of `M`. The Hochschild–Serre argument
  `Standard.finite_continuousCohomology_of_normal_of_nsmul_eq_zero` then needs finiteness only
  for coefficients killed by a power of `p`. This matters for `G_{K,S}`, whose cohomology is
  finite only for coefficients of order divisible by primes of `S`.
* **Vanishing.** `cd_p G ≤ cd_p N + cd_p (G ⧸ N)`
  (`Foundations.CohomologicalDimensionLE.of_normal`) and `cd_p U ≤ cd_p G` for closed `U`.

For `N = incl(Δ)` the inputs are: `incl(Δ) ≅ Δ` is an infinite Demushkin group
(`cohomologicalDimensionLE_geomKernel_of_continuousMulEquiv`, finiteness from
`PartI/GeomKernelFinite.lean`); the quotient is `G_{K,S}` (finite cohomology and `cd_p ≤ 2` for
`p` odd in `S`, `Standard.finite_continuousCohomology_galS`,
`Standard.subsingleton_continuousCohomology_galS`) or `G_k` (Tate, `PartI/SplitFactor.lean`).
-/

namespace SectionConjecture

open CategoryTheory TauCeti TauCeti.ContCohomology Standard PartI

section Generic

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G]

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- `Coind_U^G A` is killed by every `e` killing `A`: its elements are functions into `A`. -/
theorem nsmul_discreteCoind_eq_zero (U : Subgroup G) {A : Type} [AddCommGroup A]
    [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction U A] {e : ℕ}
    (hA : ∀ x : A, e • x = 0) (f : DiscreteCoind G U A) : e • f = 0 :=
  DiscreteCoind.ext fun g ↦ by
    let ev : DiscreteCoind G U A →+ A :=
      AddMonoidHom.mk' (fun f ↦ f g) fun f f' ↦ congrFun (DiscreteCoind.coe_add f f') g
    exact (map_nsmul ev e f).trans (hA (f g))

/-- The primes dividing the order of a finite `p`-primary group are `p`, by Cauchy's theorem. -/
theorem eq_of_prime_dvd_card_of_isPPrimaryTorsion {p : ℕ} (hp : p.Prime) {B : Type}
    [AddCommGroup B] [Finite B] (hB : IsPPrimaryTorsion p B) {q : ℕ} (hq : q.Prime)
    (hqB : q ∣ Nat.card B) : q = p := by
  have : Fact q.Prime := ⟨hq⟩
  let := Fintype.ofFinite B
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card q (Nat.card_eq_fintype_card (α := B) ▸ hqB)
  obtain ⟨k, hk⟩ := isPPrimaryTorsion_iff.1 hB x
  have : q ∣ p ^ k := hx ▸ addOrderOf_dvd_of_nsmul_eq_zero hk
  exact (Nat.prime_dvd_prime_iff_eq hq hp).1 (hq.dvd_of_dvd_pow this)

/-- **Extensions have finite `p`-primary cohomology.** Let `N` be a closed normal subgroup of a
profinite group `G`. Suppose that `Hᵇ(N, A)` is finite for every finite discrete `A` and `b`,
that `Hᵃ(G ⧸ N, B)` is finite for every finite discrete `B` killed by a power of `p` and every
`a`, and that `cd_p N ≤ β`, `cd_p (G ⧸ N) ≤ α`. Then `G` has finite `p`-primary cohomology on
every open subgroup, vanishing above degree `α + β`.

Proof: Shapiro's lemma and Hochschild–Serre for finiteness; `cd_p G ≤ α + β`
(`Foundations.CohomologicalDimensionLE.of_normal`) and `cd_p U ≤ cd_p G` for vanishing. -/
theorem hasFinitePCohomology_of_normal (p : ℕ) [Fact p.Prime] (N : Subgroup G) [N.Normal]
    (hN : IsClosed (N : Set G)) {α β : ℕ}
    (hNfin : ∀ (A : Type) [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
      [DistribMulAction N A] [ContinuousSMul N A] [Finite A] (b : ℕ),
      Finite (continuousCohomology b (ofDiscreteModule ℤ N A)))
    (hQfin : ∀ (B : Type) [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
      [DistribMulAction (G ⧸ N) B] [ContinuousSMul (G ⧸ N) B] [Finite B] (m : ℕ),
      (∀ x : B, p ^ m • x = 0) → ∀ a : ℕ,
      Finite (continuousCohomology a (ofDiscreteModule ℤ (G ⧸ N) B)))
    (hNcd : CohomologicalDimensionLE.{0} p N β)
    (hQcd : CohomologicalDimensionLE.{0} p (G ⧸ N) α) :
    HasFinitePCohomology p G := by
  have hcd := Foundations.CohomologicalDimensionLE.of_normal N hN hNcd hQcd
  refine ⟨α + β, fun U M hM ⟨n, hn⟩ i ↦ ?_⟩
  let : DistribMulAction U.toSubgroup M.V := TopRep.distribMulAction M
  have : Finite M.V := hM.finite
  have : DiscreteTopology M.V := hM.discrete
  have : ContinuousSMul U.toSubgroup M.V := ⟨hM.continuous_action⟩
  have hMe : ∀ x : M.V, p ^ n • x = 0 := fun x ↦ by
    rw [← hn]
    exact card_nsmul_eq_zero'
  have hU : IsClosed ((U.toSubgroup : Subgroup G) : Set G) := U.isClosed
  let e := (ContCohomology.ofDiscreteModuleRestrictScalarsIntIso M i).toContinuousLinearEquiv
  refine ⟨?_, fun hi ↦ ?_⟩
  · -- Shapiro's lemma and Hochschild–Serre
    have := finite_continuousCohomology_of_normal_of_nsmul_eq_zero N hN (p ^ n)
      (fun A _ _ _ _ _ _ _ b ↦ hNfin A b) (fun B _ _ _ _ _ _ hB a ↦ hQfin B n hB a)
      (DiscreteCoind G U.toSubgroup M.V) (nsmul_discreteCoind_eq_zero U.toSubgroup hMe) i
    have := Finite.of_equiv _
      (ContinuousCohomology.shapiroIso U.toSubgroup hU M.V i).toContinuousLinearEquiv.toEquiv
    exact Finite.of_equiv _ e.toEquiv
  · -- `cd_p U ≤ cd_p G ≤ α + β`
    have := (hcd.of_isClosed hU) M.V (isPPrimaryTorsion_iff.2 fun x ↦ ⟨n, hMe x⟩) i hi
    exact e.toEquiv.symm.subsingleton

end Generic

section GeomKernel

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (ρ : G →* ContinuousOut D)
  [T2Space (OuterPullback ρ)]

/-- **`cd_p incl(Δ) ≤ 2`.** Let `Δ` be a centre-free compact group isomorphic to
`SurfaceProP p g`, `g ≥ 1`, and `ρ : G → Out(Δ)` an outer action. Then
`cd_p incl(Δ) ≤ 2`: `incl(Δ) ≅ Δ` (`inclRangeInv`) is an infinite Demushkin group
(`isDemushkin_presentedProP_demushkinWordNeTwo`, `infinite_surfaceProP`), so `cd_p = 2`
(`IsDemushkin.cohomologicalDimensionAt_eq_two`), and the pullback `H³(incl(Δ), A) → H³(Δ, A)` is
injective (`injective_map_of_rightInverse`). -/
theorem cohomologicalDimensionLE_geomKernel_of_continuousMulEquiv {p g : ℕ} [Fact p.Prime]
    (hg : 1 ≤ g) (e : D ≃ₜ* SurfaceProP p g) (hc : Subgroup.center D = ⊥) :
    CohomologicalDimensionLE.{0} p (geomKernel ρ) 2 := by
  -- `SurfaceProP p g` is an infinite Demushkin group, of `cd_p = 2`
  have hD : IsDemushkin p (SurfaceProP p g) :=
    isDemushkin_presentedProP_demushkinWordNeTwo (even_two_mul g) (by omega) (dvd_zero p)
  have : Infinite (SurfaceProP p g) := infinite_surfaceProP hg
  have hcd : CohomologicalDimensionLE.{0} p (SurfaceProP p g) 2 :=
    (cohomologicalDimensionAt_le_iff p (SurfaceProP p g) 2).1
      (by rw [hD.cohomologicalDimensionAt_eq_two]; norm_num)
  have : CompactSpace (geomKernel ρ) :=
    isCompact_iff_compactSpace.mp (isCompact_range (OuterPullback.continuous_incl ρ))
  rw [cohomologicalDimensionLE_iff_forall_finite_subsingleton_succ (Fact.out : p.Prime).ne_zero]
  intro A _ _ _ _ _ _ hA
  -- `SurfaceProP p g ≅ Δ → incl(Δ)` and its inverse
  let ι : D →ₜ* geomKernel ρ :=
    ⟨(OuterPullback.incl ρ).rangeRestrict, (OuterPullback.continuous_incl ρ).subtype_mk _⟩
  let φ : SurfaceProP p g →ₜ* geomKernel ρ := ι.comp (e.symm : SurfaceProP p g →ₜ* D)
  let ψ : geomKernel ρ →ₜ* SurfaceProP p g := (e : D →ₜ* SurfaceProP p g).comp (inclRangeInv ρ hc)
  have hφψ : ∀ x, φ (ψ x) = x := fun x ↦ by
    refine Subtype.ext ?_
    change OuterPullback.incl ρ (e.symm (e (inclRangeInv ρ hc x))) = x
    rw [e.symm_apply_apply]
    exact MonoidHom.apply_ofInjective_symm (OuterPullback.incl_injective ρ hc) x
  let X := ofDiscreteModule ℤ (geomKernel ρ) A
  have hX : IsSmoothDiscrete ℤ X :=
    (isSmoothDiscrete_iff_continuousSMul X).mpr (inferInstanceAs (ContinuousSMul _ A))
  have hinj := injective_map_of_rightInverse φ ψ hφψ X hX 3
  -- `A` as a `SurfaceProP p g`-module through `φ`
  let _ : DistribMulAction (SurfaceProP p g) A :=
    DistribMulAction.compHom A (φ : SurfaceProP p g →* geomKernel ρ)
  have : ContinuousSMul (SurfaceProP p g) A := ⟨by
    change Continuous fun x : SurfaceProP p g × A ↦ φ x.1 • x.2
    exact continuous_smul.comp ((φ.continuous.comp continuous_fst).prodMk continuous_snd)⟩
  have : Subsingleton
      (continuousCohomology 3 (TopRep.res (φ : SurfaceProP p g →* geomKernel ρ) X)) :=
    hcd A hA 3 (by norm_num)
  exact hinj.subsingleton

end GeomKernel

/-- **`cd_p incl(Δ) ≤ 2`** for `Δ = GeomProP K F p` of genus `≥ 2`: `Δ ≅ SurfaceProP p g`
(`nonempty_continuousMulEquiv_geomProP`) has trivial centre (`center_geomProP_eq_bot`). -/
theorem cohomologicalDimensionLE_geomKernel {K F : Type} [Field K] [Field F] [Algebra K F]
    [CharZero F] (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F) (p : ℕ) [Fact p.Prime]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (ρ : G →* ContinuousOut (GeomProP K F p)) [T2Space (OuterPullback ρ)] :
    CohomologicalDimensionLE.{0} p (geomKernel ρ) 2 := by
  have : CharZero K := (RingHom.charZero_iff (algebraMap K F).injective).2 inferInstance
  obtain ⟨e⟩ := nonempty_continuousMulEquiv_geomProP hF p
  exact cohomologicalDimensionLE_geomKernel_of_continuousMulEquiv ρ (by omega) e
    (center_geomProP_eq_bot hF hg p)

section Global

variable {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F] [CharZero F]
  (S : Finset ℕ) (p : ℕ) [Fact p.Prime]
  {ρ : PartI.GalS K (Kbar K F) (S : Set ℕ) →* ContinuousOut (GeomProP K F p)}

omit [CharZero F] in
/-- **`Π ⧸ incl(Δ)` has finite `p`-primary cohomology** for `p` odd in `S`: it embeds into
`Hᵃ(G_{K,S}, B)` along `Π ⧸ incl(Δ) ≅ G_{K,S}` (`toQuotientGeomKernel`), which is finite by
`Standard.finite_continuousCohomology_galS`, as `p` is the only prime dividing `|B|`. -/
theorem finite_continuousCohomology_quotient_geomKernel_galS [CompactSpace (OuterPullback ρ)]
    (hp : Odd p) (hpS : p ∈ S) (B : Type) [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
    [DistribMulAction (OuterPullback ρ ⧸ geomKernel ρ) B]
    [ContinuousSMul (OuterPullback ρ ⧸ geomKernel ρ) B] [Finite B] (hB : IsPPrimaryTorsion p B)
    (a : ℕ) :
    Finite (continuousCohomology a (ofDiscreteModule ℤ (OuterPullback ρ ⧸ geomKernel ρ) B)) := by
  have : IsClosed (PartI.ramKernel K (Kbar K F) (S : Set ℕ) : Set Gal(Kbar K F/K)) :=
    Subgroup.isClosed_topologicalClosure _
  have : T2Space Gal(Kbar K F/K) := krullTopology_t2
  let φ := toQuotientGeomKernel ρ
  let ψ : OuterPullback ρ ⧸ geomKernel ρ →ₜ* PartI.GalS K (Kbar K F) (S : Set ℕ) :=
    ⟨(quotientGeomKernelEquiv ρ).toMonoidHom, continuous_quotientGeomKernelEquiv ρ⟩
  have hφψ : ∀ q, φ (ψ q) = q := fun q ↦ (quotientGeomKernelEquiv ρ).symm_apply_apply q
  have hcard (q : ℕ) (hq : q.Prime) (hqB : q ∣ Nat.card B) : q = p :=
    eq_of_prime_dvd_card_of_isPPrimaryTorsion (Fact.out : p.Prime) hB hq hqB
  have hodd : Odd (Nat.card B) := by
    refine Nat.not_even_iff_odd.1 fun h ↦ ?_
    have h2 := hcard 2 Nat.prime_two (even_iff_two_dvd.1 h)
    exact Nat.not_odd_iff_even.2 even_two (h2 ▸ hp)
  have hfin : Finite (continuousCohomology a
      (TopRep.res φ.toMonoidHom (ofDiscreteModule ℤ (OuterPullback ρ ⧸ geomKernel ρ) B))) := by
    refine Standard.finite_continuousCohomology_galS K (Kbar K F) S _
      ⟨inferInstanceAs (Finite B), inferInstanceAs (DiscreteTopology B), ?_⟩
      (fun q hq hqB ↦ ?_) hodd a
    · exact (continuous_smul : Continuous fun x : (OuterPullback ρ ⧸ geomKernel ρ) × B ↦
        x.1 • x.2).comp ((φ.continuous_toFun.comp continuous_fst).prodMk continuous_snd)
    · rw [hcard q hq hqB]
      exact hpS
  exact @Finite.of_injective _ _ hfin _ (LevelEdgeLim.map_injective_of_section φ ψ hφψ _ a)

omit [CharZero F] in
/-- **`cd_p (Π ⧸ incl(Δ)) ≤ 2`** for `p` odd in `S`: along `Π ⧸ incl(Δ) ≅ G_{K,S}`, by
`Standard.subsingleton_continuousCohomology_galS` (a finite `p`-primary module has odd order). -/
theorem cohomologicalDimensionLE_quotient_geomKernel_galS [CompactSpace (OuterPullback ρ)]
    (hp : Odd p) (hpS : p ∈ S) :
    CohomologicalDimensionLE.{0} p (OuterPullback ρ ⧸ geomKernel ρ) 2 := by
  have : IsClosed (PartI.ramKernel K (Kbar K F) (S : Set ℕ) : Set Gal(Kbar K F/K)) :=
    Subgroup.isClosed_topologicalClosure _
  have : T2Space Gal(Kbar K F/K) := krullTopology_t2
  rw [cohomologicalDimensionLE_iff_forall_finite_subsingleton_succ (Fact.out : p.Prime).ne_zero]
  intro B _ _ _ _ _ _ hB
  let φ := toQuotientGeomKernel ρ
  let ψ : OuterPullback ρ ⧸ geomKernel ρ →ₜ* PartI.GalS K (Kbar K F) (S : Set ℕ) :=
    ⟨(quotientGeomKernelEquiv ρ).toMonoidHom, continuous_quotientGeomKernelEquiv ρ⟩
  have hφψ : ∀ q, φ (ψ q) = q := fun q ↦ (quotientGeomKernelEquiv ρ).symm_apply_apply q
  have hcard (q : ℕ) (hq : q.Prime) (hqB : q ∣ Nat.card B) : q = p :=
    eq_of_prime_dvd_card_of_isPPrimaryTorsion (Fact.out : p.Prime) hB hq hqB
  have hodd : Odd (Nat.card B) := by
    refine Nat.not_even_iff_odd.1 fun h ↦ ?_
    have h2 := hcard 2 Nat.prime_two (even_iff_two_dvd.1 h)
    exact Nat.not_odd_iff_even.2 even_two (h2 ▸ hp)
  have : Subsingleton (continuousCohomology 3
      (TopRep.res (φ : PartI.GalS K (Kbar K F) (S : Set ℕ) →* OuterPullback ρ ⧸ geomKernel ρ)
        (ofDiscreteModule ℤ (OuterPullback ρ ⧸ geomKernel ρ) B))) := by
    refine Standard.subsingleton_continuousCohomology_galS K (Kbar K F) (S : Set ℕ) _
      ⟨inferInstanceAs (Finite B), inferInstanceAs (DiscreteTopology B), ?_⟩
      (fun q hq hqB ↦ ?_) hodd le_rfl
    · exact (continuous_smul : Continuous fun x : (OuterPullback ρ ⧸ geomKernel ρ) × B ↦
        x.1 • x.2).comp ((φ.continuous_toFun.comp continuous_fst).prodMk continuous_snd)
    · rw [hcard q hq hqB]
      exact hpS
  exact (LevelEdgeLim.map_injective_of_section φ ψ hφψ _ 3).subsingleton

/-- **`Π` has finite `p`-primary cohomology** (draft §5, splitglobal.tex l.289–295). Let `F/K`
be the function field of a curve of genus `g ≥ 2` over a number field, `p` an odd prime in the
finite set `S`, and `ρ : G_{K,S} → Out(Δ)` a continuous outer action on `Δ = GeomProP K F p`.
Then `Π = OuterPullback ρ` has finite cohomology with finite discrete `p`-primary coefficients
in every degree on every open subgroup, vanishing above degree four
(`hasFinitePCohomology_of_normal` for `incl(Δ) ⊆ Π`). -/
theorem hasFinitePCohomology_outerPullback_galS (hF : IsCurveFunctionField K F)
    (hg : 2 ≤ genus K F) (hp : Odd p) (hpS : p ∈ S) (hρ : Continuous ρ) :
    HasFinitePCohomology p (OuterPullback ρ) := by
  have : CharZero K := (RingHom.charZero_iff (algebraMap K F).injective).2 inferInstance
  have hD := LevelEdgeLim.isTopologicallyFinitelyGenerated (K := K) (F := F) p hF
  have : TotallyDisconnectedSpace Gal(Kbar K F/K) :=
    inferInstanceAs (TotallyDisconnectedSpace (InfiniteGalois.profiniteGalGrp K (Kbar K F)))
  have : IsClosed (PartI.ramKernel K (Kbar K F) (S : Set ℕ) : Set Gal(Kbar K F/K)) :=
    Subgroup.isClosed_topologicalClosure _
  have := OuterPullback.compactSpace ρ hD hρ
  have := OuterPullback.t2Space ρ hD
  have := OuterPullback.totallyDisconnectedSpace ρ hD
  obtain ⟨e⟩ := nonempty_continuousMulEquiv_geomProP hF p
  exact hasFinitePCohomology_of_normal p (geomKernel ρ) (LevelEdgeLim.isClosed_geomKernel ρ)
    (fun A _ _ _ _ _ _ b ↦ finite_continuousCohomology_geomKernel_of_continuousMulEquiv ρ
      (by omega) e (center_geomProP_eq_bot hF hg p) A b)
    (fun B _ _ _ _ _ _ m hB a ↦ finite_continuousCohomology_quotient_geomKernel_galS S p hp hpS B
      (isPPrimaryTorsion_iff.2 fun x ↦ ⟨m, hB x⟩) a)
    (cohomologicalDimensionLE_geomKernel hF hg p ρ)
    (cohomologicalDimensionLE_quotient_geomKernel_galS S p hp hpS)

end Global

/-- **`Π_v` has finite `p`-primary cohomology** (draft §5, splitglobal.tex l.289–295). Let `F/K`
be the function field of a curve of genus `g ≥ 2` over a number field, `k` a finite extension of
`ℚ_ℓ` for a prime `ℓ` (possibly `ℓ = p`) and `ρ : G_k → Out(Δ)` a continuous outer action on
`Δ = GeomProP K F p`. Then `Π_v = OuterPullback ρ` has finite cohomology with finite discrete
`p`-primary coefficients in every degree on every open subgroup, vanishing above degree four
(`hasFinitePCohomology_of_normal` for `incl(Δ) ⊆ Π_v`, with Tate's finiteness and `cd_p G_k = 2`
from `PartI/SplitFactor.lean`). -/
theorem hasFinitePCohomology_outerPullback_local {K F : Type} [Field K] [NumberField K] [Field F]
    [Algebra K F] [CharZero F] (p : ℕ) [Fact p.Prime] (ℓ : ℕ) [Fact ℓ.Prime] (k : Type) [Field k]
    [Algebra ℚ_[ℓ] k] [FiniteDimensional ℚ_[ℓ] k] (hF : IsCurveFunctionField K F)
    (hg : 2 ≤ genus K F)
    {ρ : Field.absoluteGaloisGroup k →* ContinuousOut (GeomProP K F p)} (hρ : Continuous ρ) :
    HasFinitePCohomology p (OuterPullback ρ) := by
  have hD := LevelEdgeLim.isTopologicallyFinitelyGenerated (K := K) (F := F) p hF
  have : T2Space (Field.absoluteGaloisGroup k) :=
    inferInstanceAs (T2Space Gal(AlgebraicClosure k/k))
  have : TotallyDisconnectedSpace (Field.absoluteGaloisGroup k) :=
    inferInstanceAs (TotallyDisconnectedSpace Gal(AlgebraicClosure k/k))
  have : CompactSpace (Field.absoluteGaloisGroup k) :=
    inferInstanceAs (CompactSpace Gal(AlgebraicClosure k/k))
  have := OuterPullback.compactSpace ρ hD hρ
  have := OuterPullback.t2Space ρ hD
  have := OuterPullback.totallyDisconnectedSpace ρ hD
  exact hasFinitePCohomology_of_normal p (geomKernel ρ) (LevelEdgeLim.isClosed_geomKernel ρ)
    (fun A _ _ _ _ _ _ b ↦ finite_continuousCohomology_geomKernel p hF A b)
    (fun B _ _ _ _ _ _ _ _ a ↦ finite_continuousCohomology_quotient_geomKernel p ℓ B a)
    (cohomologicalDimensionLE_geomKernel hF hg p ρ)
    (cohomologicalDimensionLE_quotient_geomKernel p ℓ)

end SectionConjecture
