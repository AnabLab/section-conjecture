import SectionConjecture.PartI.LevelEdgeLift
import SectionConjecture.PartI.LocalLevelEdge
import SectionConjecture.PartI.OuterPullbackFinite
import SectionConjecture.PartI.RatPermSpec
import SectionConjecture.Standard.CohomologyRationalization
import SectionConjecture.Standard.OuterPullbackCohomology

/-!
# Orthogonality at the finite levels

Inputs for `exists_pow_smul_levelDot_cup_eq_zero_of_orthogonal` (`GlobalImageLocal.lean`, draft
§5, splitglobal.tex l.331–333 and l.362–369). Here `Π_v = OuterPullback (ρ.comp ιv)` is the
local group at a finite extension `k` of `ℚ_p`, and the coefficients are the restrictions to
`Π_v` of the global permutation modules `ℤ_p[Γ/P](1)` and `ℤ/p^m[Γ/P](1)`.

* `levelDot_cup_comap_eq_zero_of_edge_eq_zero`: filtration three vanishes. A local class of
  geometric degree zero pairs to zero with the localization of a global class at level `m`
  whose edge class vanishes.
* `exists_pow_smul_levelDot_cup_reduceH_eq_zero`: a power of `p` that does not depend on `m`
  makes a local class, orthogonal rationally to the localizations of all global classes,
  orthogonal at every level `m` to the localizations of the reductions of integral global
  classes. The power kills the torsion of the finitely generated `H⁴(Π_v, ℤ_p(χ²))`.
* `exists_pow_smul_mem_levelEdgeSystem`: a power of `p` that does not depend on `m` makes every
  class of `H¹(G_{K,S}, A_m)` part of a compatible system. The lifting to each higher level is
  `exists_pow_smul_mem_range_levelEdgeCast` (`sorry`, `LevelEdgeLift.lean`).
* `exists_pow_smul_levelDot_cup_eq_zero`: the three combine. Take a class at level `m` of
  geometric degree zero; up to the uniform power, it is the reduction of an integral class plus
  a class with zero edge class.
* `exists_pow_smul_levelDot_cup_eq_zero_of_rat`: the goal, for a general `ιv`, with
  `exists_pow_smul_map_inclHom_eq_zero` for the restriction to `Δ`.
-/

noncomputable section

namespace SectionConjecture

open CategoryTheory TauCeti Foundations.HochschildSerre PartI

open scoped Semidirect

/-- In a finitely generated `ℤ_p`-module one power of `p` kills every element killed by some
power of `p`. -/
theorem exists_pow_smul_eq_zero_of_pow_smul_eq_zero {p : ℕ} [Fact p.Prime] (M : Type*)
    [AddCommGroup M] [Module ℤ_[p] M] [Module.Finite ℤ_[p] M] :
    ∃ t : ℕ, ∀ (z : M) (a : ℕ), (p : ℤ_[p]) ^ a • z = 0 → (p : ℤ_[p]) ^ t • z = 0 := by
  let f : ℕ →o Submodule ℤ_[p] M :=
    ⟨fun a ↦ LinearMap.ker ((p : ℤ_[p]) ^ a • LinearMap.id), fun a b hab z hz ↦ by
      simp only [LinearMap.mem_ker, LinearMap.smul_apply, LinearMap.id_apply] at hz ⊢
      rw [← Nat.sub_add_cancel hab, pow_add, mul_smul, hz, smul_zero]⟩
  obtain ⟨t, ht⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance f
  refine ⟨t, fun z a hz ↦ ?_⟩
  rcases le_total a t with h | h
  · rw [← Nat.sub_add_cancel h, pow_add, mul_smul, hz, smul_zero]
  · have hz' : z ∈ f a := LinearMap.mem_ker.mpr (by simpa using hz)
    rw [← ht a h] at hz'
    simpa using LinearMap.mem_ker.mp hz'

section LocalReduce

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (ιv : H →* G)
  (hιv : Continuous ιv) (p : ℕ) [Fact p.Prime] (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ)
  (P : Subgroup (Gamma ρ)) [Finite (Gamma ρ ⧸ P)] (m : ℕ)

/-- Reduction modulo `p^m` commutes with localization from `Π` to `Π_v`. -/
theorem map_comapHom_reduceH (n : ℕ) (z : continuousCohomology n (twistPermRep p s χ P)) :
    ContinuousCohomology.map (OuterPullback.comapHom ρ ιv hιv)
        (Y := TopRep.res (OuterPullback.comap ρ ιv) (levelModRep p s χ P m)) (𝟙 _) n
        (reduceH p s χ P m n z) =
      localReduceH ιv p s χ P m n (ContinuousCohomology.map (OuterPullback.comapHom ρ ιv hιv)
        (Y := TopRep.res (OuterPullback.comap ρ ιv) (twistPermRep p s χ P)) (𝟙 _) n z) :=
  localReduceH_comap ιv hιv p s χ P m n z

omit [IsTopologicalGroup G] in
/-- **The cup product over `Π_v` commutes with reduction modulo `p^m`**, as in
`map_intTwistReduce_cup`. -/
theorem levelDot_cup_localReduceH
    (Y Z : continuousCohomology 2 (TopRep.res (OuterPullback.comap ρ ιv) (twistPermRep p s χ P))) :
    ((levelDotPairing p s χ P m).res (OuterPullback.comap ρ ιv)).cup 2 2
        (localReduceH ιv p s χ P m 2 Y) (localReduceH ιv p s χ P m 2 Z) =
      ContinuousCohomology.map (ContinuousMonoidHom.id _)
        ((TopRep.resFunctor (OuterPullback.comap ρ ιv)).map (intTwistReduce p s χ m)) (2 + 2)
        ((ContCohomology.restrictScalarsIntEquiv
          (TopRep.res (OuterPullback.comap ρ ιv) (intTwistRep ρ p χ 2)) (2 + 2)).symm
          (((intDotPairing p s χ P).res (OuterPullback.comap ρ ιv)).cup 2 2 Y Z)) := by
  have h1 : (ContCohomology.restrictScalarsIntEquiv
      (TopRep.res (OuterPullback.comap ρ ιv) (intTwistRep ρ p χ 2)) (2 + 2)).symm
        (((intDotPairing p s χ P).res (OuterPullback.comap ρ ιv)).cup 2 2 Y Z) =
      ((intDotPairing p s χ P).res (OuterPullback.comap ρ ιv)).restrictScalarsInt.cup 2 2
        ((ContCohomology.restrictScalarsIntEquiv _ 2).symm Y)
        ((ContCohomology.restrictScalarsIntEquiv _ 2).symm Z) := by
    rw [AddEquiv.symm_apply_eq, TopPairing.cup_two_two_restrictScalarsInt,
      AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  rw [h1]
  refine (((intDotPairing p s χ P).res (OuterPullback.comap ρ ιv)).restrictScalarsInt.cup_map
    ((levelDotPairing p s χ P m).res (OuterPullback.comap ρ ιv)) (ContinuousMonoidHom.id _)
    (localLevelReduce ιv p s χ P m) (localLevelReduce ιv p s χ P m)
    ((TopRep.resFunctor (OuterPullback.comap ρ ιv)).map (intTwistReduce p s χ m))
    (fun φ ψ ↦ ?_) 2 2 _ _).symm
  let := Fintype.ofFinite (Gamma ρ ⧸ P)
  let φ' : Gamma ρ ⧸ P → ℤ_[p] := φ
  let ψ' : Gamma ρ ⧸ P → ℤ_[p] := ψ
  funext _
  change PadicInt.toZModPow m (∑ t, φ' t * ψ' t) =
    ∑ t, PadicInt.toZModPow m (φ' t) * PadicInt.toZModPow m (ψ' t)
  rw [map_sum]
  simp only [map_mul]

end LocalReduce

section Inflation

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (ιv : H →* G)
  (hιv : Continuous ιv) (p : ℕ) [Fact p.Prime] (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ)
  (P : Subgroup (Gamma ρ)) [Finite (Gamma ρ ⧸ P)] (m : ℕ)

omit [CompactSpace D] [IsTopologicalGroup G] [IsTopologicalGroup H] in
/-- The `Δ`-invariants of `ℤ/p^m[Γ/P](1)` over `Π` are `Δ`-invariant over `Π_v`. -/
private def fixedComap :
    FixedPoints.addSubgroup (geomKernel ρ) (LevelMod p s χ P m) →+
      FixedPoints.addSubgroup (geomKernel (ρ.comp ιv)) (LocalLevelMod ιv p s χ P m) where
  toFun x := ⟨x.1, fun n ↦
    x.2 ⟨OuterPullback.comapHom ρ ιv hιv n, comapHom_mem_geomKernel ιv hιv n⟩⟩
  map_zero' := rfl
  map_add' _ _ := rfl

omit [CompactSpace D] [IsTopologicalGroup G] [IsTopologicalGroup H] [Finite (Gamma ρ ⧸ P)] in
private theorem fixedComap_smul (q : OuterPullback (ρ.comp ιv) ⧸ geomKernel (ρ.comp ιv))
    (x : FixedPoints.addSubgroup (geomKernel ρ) (LevelMod p s χ P m)) :
    fixedComap ιv hιv p s χ P m (quotientGeomKernelComap ιv hιv q • x) =
      q • fixedComap ιv hιv p s χ P m x := by
  induction q using QuotientGroup.induction_on with
  | H g => rfl

omit [CompactSpace D] in
open TauCeti.ContCohomology in
/-- **Localization of inflated classes**: the localization from `Π` to `Π_v` of a class
inflated from `Π / Δ` is inflated from `Π_v / Δ`. -/
private theorem exists_map_comapHom_inflation_eq [CompactSpace (OuterPullback ρ)]
    [CompactSpace (OuterPullback (ρ.comp ιv))] (hρ : Continuous ρ) (hχ : Continuous χ)
    (hP : IsOpen (P : Set (Gamma ρ))) :
    haveI := LevelMod.continuousSMul p s χ P m hρ hχ hP
    haveI := LocalLevelMod.continuousSMul ιv p s χ P m hρ hχ hP hιv
    ∀ w, ∃ w', ContinuousCohomology.map (OuterPullback.comapHom ρ ιv hιv)
        (Y := TopRep.res (OuterPullback.comap ρ ιv) (levelModRep p s χ P m)) (𝟙 _) 2
        (inflation (OuterPullback ρ) (LevelMod p s χ P m) (geomKernel ρ) 2 w) =
      inflation (OuterPullback (ρ.comp ιv)) (LocalLevelMod ιv p s χ P m)
        (geomKernel (ρ.comp ιv)) 2 w' := by
  have := LevelMod.continuousSMul p s χ P m hρ hχ hP
  have := LocalLevelMod.continuousSMul ιv p s χ P m hρ hχ hP hιv
  intro w
  obtain ⟨y, rfl⟩ := (explicitH2AddEquivContinuousCohomology _ _).surjective w
  refine ⟨explicitH2AddEquivContinuousCohomology _ _
    (explicitMap2 (OuterPullback ρ ⧸ geomKernel ρ)
      (FixedPoints.addSubgroup (geomKernel ρ) (LevelMod p s χ P m))
      (OuterPullback (ρ.comp ιv) ⧸ geomKernel (ρ.comp ιv))
      (FixedPoints.addSubgroup (geomKernel (ρ.comp ιv)) (LocalLevelMod ιv p s χ P m))
      (quotientGeomKernelComap ιv hιv) (fixedComap ιv hιv p s χ P m)
      continuous_of_discreteTopology (fixedComap_smul ιv hιv p s χ P m) y), ?_⟩
  rw [inflation_two_apply (OuterPullback ρ) (LevelMod p s χ P m) (geomKernel ρ) y]
  refine (explicitH2AddEquivContinuousCohomology_map (OuterPullback ρ) (LevelMod p s χ P m)
    (OuterPullback (ρ.comp ιv)) (LocalLevelMod ιv p s χ P m) (OuterPullback.comapHom ρ ιv hιv)
    (toLocalLevelMod ιv p s χ P m) (toLocalLevelMod_smul ιv hιv p s χ P m) _).trans
    ((congrArg (fun z ↦ explicitH2AddEquivContinuousCohomology _ _ z) ?_).trans
      (inflation_two_apply (OuterPullback (ρ.comp ιv)) (LocalLevelMod ιv p s χ P m)
        (geomKernel (ρ.comp ιv)) _).symm)
  induction y using QuotientAddGroup.induction_on with
  | H c => rfl

end Inflation

section LocalSteps

variable {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F] [CharZero F]
  (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ρ : G →* ContinuousOut (GeomProP K F p)} (ιv : Field.absoluteGaloisGroup k →* G)
  (hιv : Continuous ιv) (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ) (P : Subgroup (Gamma ρ))
  [Finite (Gamma ρ ⧸ P)]
  [CompactSpace (OuterPullback ρ)] [TotallyDisconnectedSpace (OuterPullback ρ)]
  [T2Space (OuterPullback ρ)]
  [CompactSpace (OuterPullback (ρ.comp ιv))] [TotallyDisconnectedSpace (OuterPullback (ρ.comp ιv))]
  [T2Space (OuterPullback (ρ.comp ιv))]

omit [NumberField K] in
/-- **Filtration three vanishes at level `m`** (draft §5, splitglobal.tex l.338–346, as in
`intDotPairing_cup_eq_zero`). Let `Y ∈ H²(Π_v, ℤ_p[Γ/P](1))` have geometric degree zero, and
let `X ∈ H²(Π, ℤ/p^m[Γ/P](1))₁` have zero edge class. Then the cup product at level `m` of the
reduction of `Y` with the localization of `X` vanishes: `X` is inflated from `Π / Δ`
(`edge_eq_zero_iff`), so its localization is inflated from `Π_v / Δ ≅ G_k`, and
`cd_p G_k = 2` (`Standard.cup_inflation_eq_zero_of_restriction_eq_zero`). -/
theorem levelDot_cup_comap_eq_zero_of_edge_eq_zero (hF : IsCurveFunctionField K F)
    (hg : 2 ≤ genus K F) (hρ : Continuous ρ) (hχ : Continuous χ)
    (hP : IsOpen (P : Set (Gamma ρ))) (m : ℕ)
    (Y : continuousCohomology 2 (TopRep.res (OuterPullback.comap ρ ιv) (twistPermRep p s χ P)))
    (hY : ContinuousCohomology.map (OuterPullback.inclHom (ρ.comp ιv)) (𝟙 _) 2 Y = 0)
    (X : continuousCohomology 2 (levelModRep p s χ P m))
    (hX : X ∈ restrictionKernel (OuterPullback ρ) (LevelMod p s χ P m) (geomKernel ρ))
    (he : edge (levelEdgeCoeffs p s χ P m hρ hχ hP) X = 0) :
    ((levelDotPairing p s χ P m).res (OuterPullback.comap ρ ιv)).cup 2 2
        (localReduceH ιv p s χ P m 2 Y)
        (ContinuousCohomology.map (OuterPullback.comapHom ρ ιv hιv)
          (Y := TopRep.res (OuterPullback.comap ρ ιv) (levelModRep p s χ P m)) (𝟙 _) 2 X) =
      0 := by
  have : CharZero K := (RingHom.charZero_iff (algebraMap K F).injective).2 inferInstance
  have hc := center_geomProP_eq_bot hF hg p
  have hN : IsClosed ((geomKernel ρ : Subgroup (OuterPullback ρ)) : Set (OuterPullback ρ)) :=
    (isCompact_iff_compactSpace.mpr (compactSpace_geomKernel ρ)).isClosed
  have hNv : IsClosed ((geomKernel (ρ.comp ιv) : Subgroup (OuterPullback (ρ.comp ιv))) :
      Set (OuterPullback (ρ.comp ιv))) :=
    (isCompact_iff_compactSpace.mpr (compactSpace_geomKernel (ρ.comp ιv))).isClosed
  have := LevelMod.continuousSMul p s χ P m hρ hχ hP
  have := LocalLevelMod.continuousSMul ιv p s χ P m hρ hχ hP hιv
  have hχ2 : Continuous ⇑(χ ^ 2) := (continuous_pow 2).comp hχ
  have hTop : IsOpen ((⊤ : Subgroup (Gamma ρ)) : Set (Gamma ρ)) := by
    rw [Subgroup.coe_top]
    exact isOpen_univ
  have := LocalLevelMod.continuousSMul ιv p s (χ ^ 2) ⊤ m hρ hχ2 hTop hιv
  have hC : IsPPrimaryTorsion p (LocalLevelMod ιv p s (χ ^ 2) ⊤ m) :=
    isPPrimaryTorsion_iff.mpr fun φ ↦ ⟨m, funext fun t ↦ by
      change (p ^ m) • LevelMod.toFun p s (χ ^ 2) ⊤ m φ t = 0
      rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]⟩
  obtain ⟨w, hw⟩ := (edge_eq_zero_iff (C := levelEdgeCoeffs p s χ P m hρ hχ hP) hN hX).1 he
  obtain ⟨w', hw'⟩ := exists_map_comapHom_inflation_eq ιv hιv p s χ P m hρ hχ hP w
  have hXw : ContinuousCohomology.map (OuterPullback.comapHom ρ ιv hιv)
      (Y := TopRep.res (OuterPullback.comap ρ ιv) (levelModRep p s χ P m)) (𝟙 _) 2 X =
      inflation (OuterPullback (ρ.comp ιv)) (LocalLevelMod ιv p s χ P m)
        (geomKernel (ρ.comp ιv)) 2 w' := by
    rw [← hw]
    exact hw'
  rw [hXw]
  have ha := localReduceH_mem_restrictionKernel ιv p s χ P hc m Y hY
  have h := Standard.cup_inflation_eq_zero_of_restriction_eq_zero
    (A := LocalLevelMod ιv p s χ P m) (B := LocalLevelMod ιv p s χ P m)
    (C := LocalLevelMod ιv p s (χ ^ 2) ⊤ m) (geomKernel (ρ.comp ιv)) hNv p
    (cohomologicalDimensionLE_quotient_geomKernel p p) hC
  exact h ((levelDotPairing p s χ P m).res (OuterPullback.comap ρ ιv)) _ ha w'

/-- `ℤ_p(χ²) → ℚ_p(χ²)` over `Π_v`. -/
def resRatTwistCLM :
    TopRep.res (OuterPullback.comap ρ ιv) (intTwistRep ρ p χ 2) →SL[algebraMap ℤ_[p] ℚ_[p]]
      TopRep.res (OuterPullback.comap ρ ιv) (ratTwistRep p χ 2) where
  toFun x := algebraMap ℤ_[p] ℚ_[p] (x : ℤ_[p])
  map_add' _ _ := map_add (algebraMap ℤ_[p] ℚ_[p]) _ _
  map_smul' _ _ := map_mul (algebraMap ℤ_[p] ℚ_[p]) _ _
  cont := continuous_subtype_val

omit [NumberField K] [CharZero F] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
  [TopologicalSpace G] [IsTopologicalGroup G] [Finite (Gamma ρ ⧸ P)]
  [CompactSpace (OuterPullback ρ)] [TotallyDisconnectedSpace (OuterPullback ρ)]
  [T2Space (OuterPullback ρ)]
  [CompactSpace (OuterPullback (ρ.comp ιv))] [TotallyDisconnectedSpace (OuterPullback (ρ.comp ιv))]
  [T2Space (OuterPullback (ρ.comp ιv))] in
theorem resRatTwistCLM_equivariant (g : OuterPullback (ρ.comp ιv))
    (x : TopRep.res (OuterPullback.comap ρ ιv) (intTwistRep ρ p χ 2)) :
    resRatTwistCLM p ιv χ ((TopRep.res (OuterPullback.comap ρ ιv) (intTwistRep ρ p χ 2)).ρ g x) =
      (TopRep.res (OuterPullback.comap ρ ιv) (ratTwistRep p χ 2)).ρ g
        (resRatTwistCLM p ιv χ x) := by
  change algebraMap ℤ_[p] ℚ_[p] ((((χ ^ 2) (OuterPullback.proj ρ (OuterPullback.comap ρ ιv g)) :
      ℤ_[p]ˣ) : ℤ_[p]) * (x : ℤ_[p])) =
    (((ratChar p χ ^ 2) (OuterPullback.proj ρ (OuterPullback.comap ρ ιv g)) : ℚ_[p]ˣ) : ℚ_[p]) *
      algebraMap ℤ_[p] ℚ_[p] (x : ℤ_[p])
  rw [map_mul]
  rfl

omit [NumberField K] [CharZero F] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
  [TopologicalSpace G] [IsTopologicalGroup G] [Finite (Gamma ρ ⧸ P)]
  [CompactSpace (OuterPullback ρ)] [TotallyDisconnectedSpace (OuterPullback ρ)]
  [T2Space (OuterPullback ρ)]
  [CompactSpace (OuterPullback (ρ.comp ιv))] [TotallyDisconnectedSpace (OuterPullback (ρ.comp ιv))]
  [T2Space (OuterPullback (ρ.comp ιv))] in
theorem isOpenEmbedding_resRatTwistCLM :
    Topology.IsOpenEmbedding (resRatTwistCLM (ρ := ρ) p ιv χ) :=
  PadicInt.isOpenEmbedding_coe

omit [NumberField K] [CharZero F] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
  [TopologicalSpace G] [IsTopologicalGroup G] [Finite (Gamma ρ ⧸ P)]
  [CompactSpace (OuterPullback ρ)] [TotallyDisconnectedSpace (OuterPullback ρ)]
  [T2Space (OuterPullback ρ)]
  [CompactSpace (OuterPullback (ρ.comp ιv))] [TotallyDisconnectedSpace (OuterPullback (ρ.comp ιv))]
  [T2Space (OuterPullback (ρ.comp ιv))] in
theorem exists_pow_smul_mem_range_resRatTwistCLM
    (y : TopRep.res (OuterPullback.comap ρ ιv) (ratTwistRep p χ 2)) :
    ∃ a : ℕ, (p : ℚ_[p]) ^ a • y ∈ Set.range (resRatTwistCLM (ρ := ρ) p ιv χ) := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨b, hb⟩ := pow_unbounded_of_one_lt ‖(y : ℚ_[p])‖ hp
  refine ⟨b, ?_⟩
  have hle : ‖(p : ℚ_[p]) ^ b * (y : ℚ_[p])‖ ≤ 1 := by
    rw [norm_mul, Padic.norm_p_pow, zpow_neg, zpow_natCast]
    have hpos : (0 : ℝ) < (p : ℝ) ^ b := pow_pos (by linarith) _
    rw [inv_mul_le_iff₀ hpos, mul_one]
    exact hb.le
  exact ⟨⟨_, hle⟩, rfl⟩

omit [CompactSpace (OuterPullback ρ)] [TotallyDisconnectedSpace (OuterPullback ρ)]
  [T2Space (OuterPullback ρ)] in
/-- **A uniform power of `p` gives orthogonality at every finite level** (draft §5,
splitglobal.tex l.331–333). There is `t` such that the following holds for every
`Y ∈ H²(Π_v, ℤ_p[Γ/P](1))` whose rationalization is orthogonal, for the cup product of the dot
product, to the localizations of all classes of `H²(Π, ℚ_p[Γ/P](1))`: for every `m` and every
`X ∈ H²(Π, ℤ_p[Γ/P](1))`, the reduction of `p^t Y` modulo `p^m` is orthogonal, for the dot
product at level `m`, to the localization of the reduction of `X`.

The integral cup product `Y ⌣ loc X` in `H⁴(Π_v, ℤ_p(χ²))` vanishes rationally
(`cohomologySpecialization_cup`, `cohomologySpecialization_map`), so it is killed by a power of
`p` (`Standard.exists_pow_smul_eq_zero_of_cohomologySpecialization_eq_zero`). As
`H⁴(Π_v, ℤ_p(χ²))` is finitely generated (`Standard.finite_continuousCohomology_twistRep`), one
power `p^t` kills its torsion. Its reduction modulo `p^m` is the cup product at level `m`
(`levelDot_cup_localReduceH`, `map_comapHom_reduceH`). -/
theorem exists_pow_smul_levelDot_cup_reduceH_eq_zero (hF : IsCurveFunctionField K F)
    (hg : 2 ≤ genus K F) (hρ : Continuous ρ) (hχ : Continuous χ) :
    ∃ t : ℕ, ∀ Y : continuousCohomology 2
        (TopRep.res (OuterPullback.comap ρ ιv) (twistPermRep p s χ P)),
      (∀ x : continuousCohomology 2 (ratPermRep p s χ P),
        ((dotPairing p s χ P).res (OuterPullback.comap ρ ιv)).cup 2 2
          (cohomologySpecialization (X := TopRep.res (OuterPullback.comap ρ ιv)
            (twistPermRep p s χ P)) (Y := TopRep.res (OuterPullback.comap ρ ιv)
              (ratPermRep p s χ P)) (ratPermCLM p s χ P)
            (fun g φ ↦ ratPermCLM_equivariant p s χ P (OuterPullback.comap ρ ιv g) φ) 2 Y)
          (ContinuousCohomology.map (OuterPullback.comapHom ρ ιv hιv) (X := ratPermRep p s χ P)
            (Y := TopRep.res (OuterPullback.comap ρ ιv) (ratPermRep p s χ P)) (𝟙 _) 2 x) = 0) →
      ∀ (m : ℕ) (X : continuousCohomology 2 (twistPermRep p s χ P)),
        ((levelDotPairing p s χ P m).res (OuterPullback.comap ρ ιv)).cup 2 2
          (localReduceH ιv p s χ P m 2 ((p : ℤ_[p]) ^ t • Y))
          (ContinuousCohomology.map (OuterPullback.comapHom ρ ιv hιv)
            (Y := TopRep.res (OuterPullback.comap ρ ιv) (levelModRep p s χ P m)) (𝟙 _) 2
            (reduceH p s χ P m 2 X)) = 0 := by
  have hρv : Continuous (ρ.comp ιv) := hρ.comp hιv
  have hψ : Continuous (((χ ^ 2).comp (OuterPullback.proj ρ)).comp
      (OuterPullback.comap ρ ιv)) :=
    (((hχ.pow 2).comp (OuterPullback.continuous_proj ρ)).comp
      (OuterPullback.continuous_comap ρ ιv hιv))
  have hfin : Module.Finite ℤ_[p] (continuousCohomology (2 + 2)
      (TopRep.res (OuterPullback.comap ρ ιv) (intTwistRep ρ p χ 2))) :=
    Standard.finite_continuousCohomology_twistRep p
      (hasFinitePCohomology_outerPullback_local p p k hF hg hρv) _ hψ (2 + 2)
  obtain ⟨t, ht⟩ := exists_pow_smul_eq_zero_of_pow_smul_eq_zero (p := p)
    (continuousCohomology (2 + 2) (TopRep.res (OuterPullback.comap ρ ιv) (intTwistRep ρ p χ 2)))
  refine ⟨t, fun Y hY m X ↦ ?_⟩
  have hpair : ∀ φ ψ, resRatTwistCLM p ιv χ
      (((intDotPairing p s χ P).res (OuterPullback.comap ρ ιv)).bil φ ψ) =
      ((dotPairing p s χ P).res (OuterPullback.comap ρ ιv)).bil (ratPermCLM p s χ P φ)
        (ratPermCLM p s χ P ψ) := fun φ ψ ↦ by
    let := Fintype.ofFinite (Gamma ρ ⧸ P)
    change algebraMap ℤ_[p] ℚ_[p] (∑ t, (φ : Gamma ρ ⧸ P → ℤ_[p]) t *
        (ψ : Gamma ρ ⧸ P → ℤ_[p]) t) =
      ∑ t, algebraMap ℤ_[p] ℚ_[p] ((φ : Gamma ρ ⧸ P → ℤ_[p]) t) *
        algebraMap ℤ_[p] ℚ_[p] ((ψ : Gamma ρ ⧸ P → ℤ_[p]) t)
    rw [map_sum]
    simp only [map_mul]
  have hZ : cohomologySpecialization (resRatTwistCLM p ιv χ)
      (resRatTwistCLM_equivariant p ιv χ) (2 + 2)
      (((intDotPairing p s χ P).res (OuterPullback.comap ρ ιv)).cup 2 2 Y
        (ContinuousCohomology.map (OuterPullback.comapHom ρ ιv hιv)
          (Y := TopRep.res (OuterPullback.comap ρ ιv) (twistPermRep p s χ P)) (𝟙 _) 2 X)) =
      0 := by
    rw [cohomologySpecialization_cup _ ((dotPairing p s χ P).res (OuterPullback.comap ρ ιv))
      _ _ _ hpair (fun g φ ↦ ratPermCLM_equivariant p s χ P (OuterPullback.comap ρ ιv g) φ)
      (fun g φ ↦ ratPermCLM_equivariant p s χ P (OuterPullback.comap ρ ιv g) φ)]
    rw [cohomologySpecialization_map (OuterPullback.comapHom ρ ιv hιv)
      (Y := TopRep.res (OuterPullback.comap ρ ιv) (twistPermRep p s χ P))
      (Y' := TopRep.res (OuterPullback.comap ρ ιv) (ratPermRep p s χ P)) (ratPermCLM p s χ P)
      (ratPermCLM_equivariant p s χ P) (𝟙 _) (𝟙 _) (ratPermCLM p s χ P)
      (fun g φ ↦ ratPermCLM_equivariant p s χ P (OuterPullback.comap ρ ιv g) φ) (fun _ ↦ rfl)]
    exact hY _
  obtain ⟨a, ha⟩ := Standard.exists_pow_smul_eq_zero_of_cohomologySpecialization_eq_zero
    (resRatTwistCLM p ιv χ) (resRatTwistCLM_equivariant p ιv χ)
    (isOpenEmbedding_resRatTwistCLM p ιv χ) (exists_pow_smul_mem_range_resRatTwistCLM p ιv χ)
    (2 + 2) _ hZ
  rw [map_comapHom_reduceH, levelDot_cup_localReduceH, LinearMap.map_smul₂, ht _ a ha, map_zero,
    map_zero]

omit [NumberField K] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] [IsTopologicalGroup G]
  [CompactSpace (OuterPullback ρ)] [TotallyDisconnectedSpace (OuterPullback ρ)]
  [T2Space (OuterPullback ρ)] in
/-- **Integral classes of rational geometric degree zero** (draft §5, splitglobal.tex
l.331–333). If the rationalization of `Y ∈ H²(Π_v, ℤ_p[Γ/P](1))` restricts to zero on `Δ`, then
so does `p^b Y` for some `b`
(`Standard.exists_pow_smul_eq_zero_of_cohomologySpecialization_eq_zero`). -/
theorem exists_pow_smul_map_inclHom_eq_zero
    (Y : continuousCohomology 2 (TopRep.res (OuterPullback.comap ρ ιv) (twistPermRep p s χ P)))
    (hY : ContinuousCohomology.map (OuterPullback.inclHom (ρ.comp ιv))
      (X := TopRep.res (OuterPullback.comap ρ ιv) (ratPermRep p s χ P)) (𝟙 _) 2
      (cohomologySpecialization (X := TopRep.res (OuterPullback.comap ρ ιv)
        (twistPermRep p s χ P)) (Y := TopRep.res (OuterPullback.comap ρ ιv)
          (ratPermRep p s χ P)) (ratPermCLM p s χ P)
        (fun g φ ↦ ratPermCLM_equivariant p s χ P (OuterPullback.comap ρ ιv g) φ) 2 Y) = 0) :
    ∃ b : ℕ, ContinuousCohomology.map (OuterPullback.inclHom (ρ.comp ιv))
      (X := TopRep.res (OuterPullback.comap ρ ιv) (twistPermRep p s χ P)) (𝟙 _) 2
      ((p : ℤ_[p]) ^ b • Y) = 0 := by
  have h1 := cohomologySpecialization_map (OuterPullback.inclHom (ρ.comp ιv))
    (X := TopRep.res (OuterPullback.comap ρ ιv) (twistPermRep p s χ P))
    (X' := TopRep.res (OuterPullback.comap ρ ιv) (ratPermRep p s χ P))
    (ratPermCLM p s χ P)
    (fun g φ ↦ ratPermCLM_equivariant p s χ P (OuterPullback.comap ρ ιv g) φ) (𝟙 _) (𝟙 _)
    (ratPermCLM p s χ P)
    (fun g φ ↦ ratPermCLM_equivariant p s χ P
      (OuterPullback.comap ρ ιv (OuterPullback.incl (ρ.comp ιv) g)) φ)
    (fun _ ↦ rfl) 2 Y
  refine (Standard.exists_pow_smul_eq_zero_of_cohomologySpecialization_eq_zero _ _ ?_ ?_ 2 _
    (h1.trans hY)).imp fun b hb ↦ (map_smul _ _ _).trans hb
  · exact isOpenEmbedding_ratPermCLM p s χ P
  · exact exists_pow_smul_mem_range_ratPermCLM p s χ P

end LocalSteps

section Uniform

variable {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F] [CharZero F]
  (Kb : Type) [Field Kb] [Algebra K Kb] [IsAlgClosure K Kb] [CharZero Kb]
  (S : Finset ℕ) (p : ℕ) [Fact p.Prime]
  {ρ : PartI.GalS K Kb (S : Set ℕ) →* ContinuousOut (GeomProP K F p)}
  [CompactSpace (OuterPullback ρ)] [TotallyDisconnectedSpace (OuterPullback ρ)]
  (s : AbelianSplitting ρ) (χ : PartI.GalS K Kb (S : Set ℕ) →* ℤ_[p]ˣ)
  (H : Subgroup (Gamma ρ)) [Finite (Gamma ρ ⧸ H)]

/-- **A uniform power of `p` lifts the classes at level `m` to compatible systems** (draft §5,
splitglobal.tex l.362–369). Let `K` be a number field, `S` a finite set of primes containing
`p`, and `ρ : G_{K,S} → Out(Δ)` a continuous outer action on `Δ = GeomProP K F p`. Let
`A_m = H¹(incl(Δ), ℤ/p^m[Γ/H](1))`, for an open subgroup `H ≤ Γ` of finite index. Then there is
`e` such that for every `m`, `p^e` times every class of `H¹(Π ⧸ incl(Δ), A_m)` is the level-`m`
term of a compatible system in `lim_{m'} H¹(Π ⧸ incl(Δ), A_{m'})` (`levelEdgeSystem`).

Proof sketch. `A = lim_{m'} A_{m'}` is a finitely generated free `ℤ_p`-module with
`A / p^m = A_m`: by Shapiro, `A_m` is a sum of the groups `H¹(Δ', ℤ/p^m)` for open subgroups `Δ'`
of the pro-`p` surface group `Δ`, whose abelianizations are free over `ℤ_p`. So the obstruction
to lifting a class of `H¹(Π ⧸ incl(Δ), A_m)` to `H¹(Π ⧸ incl(Δ), A)` lies in
`H²(Π ⧸ incl(Δ), A)[p^m]`, by the cohomology sequence of `0 → A → A → A_m → 0` (multiplication
by `p^m`) for continuous cochains. With `Π ⧸ incl(Δ) ≅ G_{K,S}`, the group `H²(G_{K,S}, A)` is
finitely generated over `ℤ_p` ("finite generation of the integral second cohomology over `ℤ_p`",
l.366–369; J. Tate, *Relations between K₂ and Galois cohomology*, Invent. Math. 36 (1976),
257–274, Proposition 2.2, with the finiteness of `H²(G_{K,S}, -)` on finite `p`-primary modules,
J. Neukirch, A. Schmidt and K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (8.3.20)). So a
power `p^e` kills its torsion, and the image of a lift in every `H¹(Π ⧸ incl(Δ), A_{m'})` is the
compatible system. Needs further decomposition.

Proof: from `exists_pow_smul_mem_range_levelEdgeCast`, `LevelEdgeLim.finite_levelEdgeH` and
`LevelEdgeLim.exists_mem_levelEdgeSystem_eq_of_mem_range`. -/
theorem exists_pow_smul_mem_levelEdgeSystem (hF : IsCurveFunctionField K F) (hpS : p ∈ S)
    (hρ : Continuous ρ) (hχ : Continuous χ) (hH : IsOpen (H : Set (Gamma ρ))) :
    ∃ e : ℕ, ∀ (m : ℕ) (c : LevelEdgeH p s χ H hρ hχ hH m),
      ∃ y ∈ levelEdgeSystem p s χ H hρ hχ hH, y m = p ^ e • c := by
  obtain ⟨e, he⟩ := exists_pow_smul_mem_range_levelEdgeCast Kb S p s χ H hF hpS hρ hχ hH
  exact ⟨e, fun _ c ↦ LevelEdgeLim.exists_mem_levelEdgeSystem_eq_of_mem_range p s χ H hρ hχ hH
    (LevelEdgeLim.finite_levelEdgeH Kb S p s χ H hF hρ hχ hH) (p ^ e • c) fun _ h ↦ he h c⟩

end Uniform

section EdgeNsmul

private theorem cohomologySpecialization_pow_smul {p : ℕ} [Fact p.Prime] {G : Type} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] {X : TopRep ℤ_[p] G} {Y : TopRep ℚ_[p] G}
    (f : X →SL[algebraMap ℤ_[p] ℚ_[p]] Y) (hf : ∀ g x, f (X.ρ g x) = Y.ρ g (f x)) (n b : ℕ)
    (z : continuousCohomology n X) :
    cohomologySpecialization f hf n ((p : ℤ_[p]) ^ b • z) =
      (p : ℚ_[p]) ^ b • cohomologySpecialization f hf n z := by
  rw [LinearMap.map_smulₛₗ, map_pow, map_natCast]

private theorem nsmul_cup_eq_zero {R A B B' C F : Type*} [CommSemiring R] [AddCommMonoid A]
    [AddCommMonoid B] [AddCommMonoid B'] [AddCommMonoid C] [Module R A] [Module R B]
    [Module R C] [FunLike F B' B] [AddMonoidHomClass F B' B]
    (f : A →ₗ[R] B →ₗ[R] C) (loc : F) (a : A) (x d r : B') (n : ℕ) (hx : n • x = d + r)
    (hd : f a (loc d) = 0) (hr : f a (loc r) = 0) : f (n • a) (loc x) = 0 := by
  rw [map_nsmul, LinearMap.smul_apply, ← map_nsmul, ← map_nsmul, hx, map_add, map_add, hd, hr,
    add_zero]

private theorem edge_nsmul' {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [CompactSpace Q] [TotallyDisconnectedSpace Q]
    {N : Subgroup Q} [N.Normal] {C : EdgeCoefficients Q N} (hN : IsClosed (N : Set Q))
    {w : continuousCohomology 2 (ofDiscreteModule ℤ Q C.M)}
    (hw : w ∈ restrictionKernel Q C.M N) (j : ℕ) : edge C (j • w) = j • edge C w := by
  induction j with
  | zero =>
    have h := edge_add hN (zero_mem (restrictionKernel Q C.M N))
      (zero_mem (restrictionKernel Q C.M N)) (C := C)
    rw [add_zero] at h
    simpa using h
  | succ j ih =>
    rw [succ_nsmul, edge_add hN (nsmul_mem hw j) hw, ih, succ_nsmul]

end EdgeNsmul

section Assembly

variable {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F] [CharZero F]
  (Kb : Type) [Field Kb] [Algebra K Kb] [IsAlgClosure K Kb] [CharZero Kb]
  (S : Finset ℕ) (p : ℕ) [Fact p.Prime]
  {k : Type} [Field k] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
  {ρ : PartI.GalS K Kb (S : Set ℕ) →* ContinuousOut (GeomProP K F p)}
  (ιv : Field.absoluteGaloisGroup k →* PartI.GalS K Kb (S : Set ℕ)) (hιv : Continuous ιv)
  (s : AbelianSplitting ρ) (χ : PartI.GalS K Kb (S : Set ℕ) →* ℤ_[p]ˣ) (P : Subgroup (Gamma ρ))
  [Finite (Gamma ρ ⧸ P)]
  [CompactSpace (OuterPullback ρ)] [TotallyDisconnectedSpace (OuterPullback ρ)]
  [T2Space (OuterPullback ρ)]
  [CompactSpace (OuterPullback (ρ.comp ιv))] [TotallyDisconnectedSpace (OuterPullback (ρ.comp ιv))]
  [T2Space (OuterPullback (ρ.comp ιv))]

set_option maxHeartbeats 400000 in
/-- **A uniform power of `p` makes a local class orthogonal at every finite level** (draft §5,
splitglobal.tex l.331–333 and l.362–369). There is `c` such that the following holds for every
`Y ∈ H²(Π_v, ℤ_p[Γ/P](1))` of geometric degree zero whose rationalization is orthogonal to the
localizations of all classes of `H²(Π, ℚ_p[Γ/P](1))`: for every `m`, the reduction of `p^c Y`
modulo `p^m` is orthogonal, for the dot product at level `m`, to the localizations of all
classes of geometric degree zero in `H²(Π, ℤ/p^m[Γ/P](1))`.

Take `c = t + e`, with `t` from `exists_pow_smul_levelDot_cup_reduceH_eq_zero` and `e` from
`exists_pow_smul_mem_levelEdgeSystem`. For `X'` at level `m`, `p^e` times its edge class is the
level-`m` term of a compatible system, which is the edge system of an integral class `X''` of
geometric degree zero (`exists_levelEdgeMod_eq`). So `p^e X' − X''` reduced has zero edge class,
and pairs to zero with the reduction of `p^t Y` (`levelDot_cup_comap_eq_zero_of_edge_eq_zero`),
while the reduction of `X''` does by the choice of `t`. -/
theorem exists_pow_smul_levelDot_cup_eq_zero (hF : IsCurveFunctionField K F)
    (hg : 2 ≤ genus K F) (hp : Odd p) (hpS : p ∈ S) (hρ : Continuous ρ) (hχ : Continuous χ)
    (hP : IsOpen (P : Set (Gamma ρ))) :
    ∃ c : ℕ, ∀ Y : continuousCohomology 2
        (TopRep.res (OuterPullback.comap ρ ιv) (twistPermRep p s χ P)),
      ContinuousCohomology.map (OuterPullback.inclHom (ρ.comp ιv)) (𝟙 _) 2 Y = 0 →
      (∀ x : continuousCohomology 2 (ratPermRep p s χ P),
        ((dotPairing p s χ P).res (OuterPullback.comap ρ ιv)).cup 2 2
          (cohomologySpecialization (X := TopRep.res (OuterPullback.comap ρ ιv)
            (twistPermRep p s χ P)) (Y := TopRep.res (OuterPullback.comap ρ ιv)
              (ratPermRep p s χ P)) (ratPermCLM p s χ P)
            (fun g φ ↦ ratPermCLM_equivariant p s χ P (OuterPullback.comap ρ ιv g) φ) 2 Y)
          (ContinuousCohomology.map (OuterPullback.comapHom ρ ιv hιv) (X := ratPermRep p s χ P)
            (Y := TopRep.res (OuterPullback.comap ρ ιv) (ratPermRep p s χ P)) (𝟙 _) 2 x) = 0) →
      ∀ (m : ℕ) (X' : continuousCohomology 2 (levelModRep p s χ P m)),
        ContinuousCohomology.map (OuterPullback.inclHom ρ) (𝟙 _) 2 X' = 0 →
        ((levelDotPairing p s χ P m).res (OuterPullback.comap ρ ιv)).cup 2 2
          (localReduceH ιv p s χ P m 2 ((p : ℤ_[p]) ^ c • Y))
          (ContinuousCohomology.map (OuterPullback.comapHom ρ ιv hιv)
            (Y := TopRep.res (OuterPullback.comap ρ ιv) (levelModRep p s χ P m)) (𝟙 _) 2 X') =
          0 := by
  have : CharZero K := (RingHom.charZero_iff (algebraMap K F).injective).2 inferInstance
  have hc := center_geomProP_eq_bot hF hg p
  have hN : IsClosed ((geomKernel ρ : Subgroup (OuterPullback ρ)) : Set (OuterPullback ρ)) :=
    (isCompact_iff_compactSpace.mpr (compactSpace_geomKernel ρ)).isClosed
  obtain ⟨t, ht⟩ := exists_pow_smul_levelDot_cup_reduceH_eq_zero p ιv hιv s χ P hF hg hρ hχ
  obtain ⟨e, he⟩ := exists_pow_smul_mem_levelEdgeSystem Kb S p s χ P hF hpS hρ hχ hP
  refine ⟨e + t, fun Y hY hYo m X' hX' ↦ ?_⟩
  have hYt : ContinuousCohomology.map (OuterPullback.inclHom (ρ.comp ιv)) (𝟙 _) 2
      ((p : ℤ_[p]) ^ t • Y) = 0 := by
    rw [map_smul, hY, smul_zero]
  have hX'k := res_geomKernel_eq_zero ρ hc (levelModRep p s χ P m) 2 X' hX'
  obtain ⟨y, hy, hym⟩ := he m (edge (levelEdgeCoeffs p s χ P m hρ hχ hP) X')
  obtain ⟨X'', hX''0, hX''⟩ := exists_levelEdgeMod_eq Kb S p s χ P hF hp hpS hρ hχ hP y hy
  have hred := reduceH_mem_restrictionKernel p s χ P hc m X'' hX''0
  have hDk : p ^ e • X' - reduceH p s χ P m 2 X'' ∈
      restrictionKernel (OuterPullback ρ) (LevelMod p s χ P m) (geomKernel ρ) :=
    sub_mem (nsmul_mem hX'k _) hred
  have hDe : edge (levelEdgeCoeffs p s χ P m hρ hχ hP)
      (p ^ e • X' - reduceH p s χ P m 2 X'') = 0 := by
    have h := (congrArg (edge (levelEdgeCoeffs p s χ P m hρ hχ hP))
      (sub_add_cancel (p ^ e • X') (reduceH p s χ P m 2 X''))).symm.trans
        (edge_add (C := levelEdgeCoeffs p s χ P m hρ hχ hP) hN hDk hred)
    have h' : edge (levelEdgeCoeffs p s χ P m hρ hχ hP) (reduceH p s χ P m 2 X'') =
        p ^ e • edge (levelEdgeCoeffs p s χ P m hρ hχ hP) X' := (hX'' m).trans hym
    exact add_eq_right.mp (((edge_nsmul' (C := levelEdgeCoeffs p s χ P m hρ hχ hP) hN hX'k
      (p ^ e)).symm.trans h).symm.trans h'.symm)
  have hsm : (p : ℤ_[p]) ^ (e + t) • Y = (p ^ e : ℕ) • ((p : ℤ_[p]) ^ t • Y) :=
    ((congrArg (· • Y) (by rw [pow_add, Nat.cast_pow] :
      (p : ℤ_[p]) ^ (e + t) = ((p ^ e : ℕ) : ℤ_[p]) * (p : ℤ_[p]) ^ t)).trans
        (mul_smul _ _ Y)).trans (Nat.cast_smul_eq_nsmul ℤ_[p] _ _)
  have hlin : localReduceH ιv p s χ P m 2 ((p ^ e : ℕ) • ((p : ℤ_[p]) ^ t • Y)) =
      (p ^ e : ℕ) • localReduceH ιv p s χ P m 2 ((p : ℤ_[p]) ^ t • Y) := by
    simp only [localReduceH, map_nsmul]
  rewrite [hsm, hlin]
  exact nsmul_cup_eq_zero _ _ _ _ _ _ _
    (sub_add_cancel (p ^ e • X') (reduceH p s χ P m 2 X'')).symm
    (levelDot_cup_comap_eq_zero_of_edge_eq_zero p ιv hιv s χ P hF hg hρ hχ hP m _ hYt _ hDk hDe)
    (ht Y hYo m X'')

/-- **A uniform power of `p` makes the reductions orthogonal at every finite level**, the
statement of `exists_pow_smul_levelDot_cup_eq_zero_of_orthogonal` (`GlobalImageLocal.lean`) for a
general `ιv`: `exists_pow_smul_map_inclHom_eq_zero` and
`exists_pow_smul_levelDot_cup_eq_zero`. -/
theorem exists_pow_smul_levelDot_cup_eq_zero_of_rat (hF : IsCurveFunctionField K F)
    (hg : 2 ≤ genus K F) (hp : Odd p) (hpS : p ∈ S) (hρ : Continuous ρ) (hχ : Continuous χ)
    (hP : IsOpen (P : Set (Gamma ρ)))
    (Y : continuousCohomology 2 (TopRep.res (OuterPullback.comap ρ ιv) (twistPermRep p s χ P)))
    (hr : ContinuousCohomology.map (OuterPullback.inclHom (ρ.comp ιv))
      (X := TopRep.res (OuterPullback.comap ρ ιv) (ratPermRep p s χ P)) (𝟙 _) 2
      (cohomologySpecialization (X := TopRep.res (OuterPullback.comap ρ ιv)
        (twistPermRep p s χ P)) (Y := TopRep.res (OuterPullback.comap ρ ιv)
          (ratPermRep p s χ P)) (ratPermCLM p s χ P)
        (fun g φ ↦ ratPermCLM_equivariant p s χ P (OuterPullback.comap ρ ιv g) φ) 2 Y) = 0)
    (ho : ∀ x : continuousCohomology 2 (ratPermRep p s χ P),
      ((dotPairing p s χ P).res (OuterPullback.comap ρ ιv)).cup 2 2
        (cohomologySpecialization (X := TopRep.res (OuterPullback.comap ρ ιv)
          (twistPermRep p s χ P)) (Y := TopRep.res (OuterPullback.comap ρ ιv)
            (ratPermRep p s χ P)) (ratPermCLM p s χ P)
          (fun g φ ↦ ratPermCLM_equivariant p s χ P (OuterPullback.comap ρ ιv g) φ) 2 Y)
        (ContinuousCohomology.map (OuterPullback.comapHom ρ ιv hιv) (X := ratPermRep p s χ P)
          (Y := TopRep.res (OuterPullback.comap ρ ιv) (ratPermRep p s χ P)) (𝟙 _) 2 x) = 0) :
    ∃ a : ℕ, ContinuousCohomology.map (OuterPullback.inclHom (ρ.comp ιv))
        (X := TopRep.res (OuterPullback.comap ρ ιv) (twistPermRep p s χ P)) (𝟙 _) 2
        ((p : ℤ_[p]) ^ a • Y) = 0 ∧
      ∀ (m : ℕ) (X' : continuousCohomology 2 (levelModRep p s χ P m)),
        ContinuousCohomology.map (OuterPullback.inclHom ρ) (𝟙 _) 2 X' = 0 →
        ((levelDotPairing p s χ P m).res (OuterPullback.comap ρ ιv)).cup 2 2
          (localReduceH ιv p s χ P m 2 ((p : ℤ_[p]) ^ a • Y))
          (ContinuousCohomology.map (OuterPullback.comapHom ρ ιv hιv)
            (Y := TopRep.res (OuterPullback.comap ρ ιv) (levelModRep p s χ P m)) (𝟙 _) 2 X') =
          0 := by
  obtain ⟨b, hb⟩ := exists_pow_smul_map_inclHom_eq_zero p ιv s χ P Y hr
  obtain ⟨c, hc⟩ := exists_pow_smul_levelDot_cup_eq_zero Kb S p ιv hιv s χ P hF hg hp hpS hρ hχ hP
  have hsm : (p : ℤ_[p]) ^ (c + b) • Y = (p : ℤ_[p]) ^ c • ((p : ℤ_[p]) ^ b • Y) :=
    (congrArg (· • Y) (pow_add _ c b)).trans (mul_smul _ _ Y)
  refine ⟨c + b, ?_, fun m X' hX' ↦ ?_⟩
  · rewrite [hsm, map_smul, hb]
    exact smul_zero _
  · rewrite [hsm]
    refine hc _ hb (fun x ↦ ?_) m X' hX'
    rewrite [cohomologySpecialization_pow_smul, LinearMap.map_smul₂, ho x]
    exact smul_zero _

end Assembly

end SectionConjecture
