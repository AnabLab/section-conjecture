import SectionConjecture.PartI.OuterPullbackLocal
import SectionConjecture.PartI.MetroClassesLim

/-!
# Finite `p`-primary cohomology over `G_{K,S}`

The global part of the hypothesis of `lem:approx` in draft §5, splitglobal.tex l.289–295.
The local case and the argument for a closed normal subgroup are in `OuterPullbackLocal.lean`.
-/

namespace SectionConjecture

open CategoryTheory TauCeti TauCeti.ContCohomology Standard PartI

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

end SectionConjecture
