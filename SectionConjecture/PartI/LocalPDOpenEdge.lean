import SectionConjecture.PartI.LocalPDOpenFinite
import SectionConjecture.PartI.GeomKernelFinite
import SectionConjecture.Standard.HochschildSerreEdgeRational
import SectionConjecture.Standard.LocalDualityRational

/-!
# Finite cohomology of `Δ_U` and `G_L`

Inputs for `exists_resGeomTwist_ne_zero` (`LocalPDOpen.lean`, draft §5, splitglobal.tex
l.331–346). It applies `Standard.exists_restriction_eq_of_forall_conjAction_eq` to the extension
`1 → Δ_U → U → G_L → 1` of an open subgroup `U` of `Π_v`, which asks for finite cohomology with
finite `p`-primary coefficients on `Δ_U` and on `G_L`, and for `cd_p G_L ≤ 2`.

* `finite_continuousCohomology_of_isOpen`: finite cohomology with finite coefficients passes to
  open subgroups of a profinite group (Shapiro's lemma).
* `finite_continuousCohomology_of_continuousMulEquiv_surfaceProP`: a group isomorphic to a pro-`p`
  surface group of genus `≥ 1` has finite cohomology with finite coefficients.
* `finite_continuousCohomology_geomProP_of_isOpen`,
  `finite_continuousCohomology_absoluteGaloisGroup_of_isOpen`,
  `cohomologicalDimensionLE_absoluteGaloisGroup_of_isClosed`: the cases `Δ_U ⊆ Δ` and `G_L ⊆ G_k`.
-/

noncomputable section

namespace SectionConjecture

open CategoryTheory TauCeti TauCeti.ContCohomology Standard PartI

section Shapiro

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G]

/-- **Finite cohomology passes to open subgroups.** If a profinite group `G` has finite cohomology
with every finite discrete coefficient module, so does every open subgroup `H`: by Shapiro's lemma
`Hᵃ(H, A) ≅ Hᵃ(G, Coind_H^G A)` (`ContinuousCohomology.shapiroIso`), and `Coind_H^G A` is finite,
as `H` has finite index. -/
theorem finite_continuousCohomology_of_isOpen
    (hG : ∀ (B : Type) [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
      [DistribMulAction G B] [ContinuousSMul G B] [Finite B] (a : ℕ),
      Finite (continuousCohomology a (ofDiscreteModule ℤ G B)))
    (H : Subgroup G) (hH : IsOpen (H : Set G)) (A : Type) [AddCommGroup A] [TopologicalSpace A]
    [DiscreteTopology A] [DistribMulAction H A] [ContinuousSMul H A] [Finite A] (a : ℕ) :
    Finite (continuousCohomology a (ofDiscreteModule ℤ H A)) := by
  have := Subgroup.quotient_finite_of_isOpen H hH
  have : H.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have := hG (DiscreteCoind G H A) a
  exact Finite.of_equiv _ (ContinuousCohomology.shapiroIso H (H.isClosed_of_isOpen hH) A
    a).toContinuousLinearEquiv.toEquiv

end Shapiro

/-- **A pro-`p` surface group has finite cohomology with finite coefficients.** Let `D` be a
compact group isomorphic to `SurfaceProP p g` with `g ≥ 1`. Then `Hᵇ(D, A)` is finite for every
finite discrete `D`-module `A` and every `b`: `SurfaceProP p g` is an infinite Demushkin group
(`isDemushkin_presentedProP_demushkinWordNeTwo`, `infinite_surfaceProP`) with finite
`Hᵇ(-, 𝔽_p)` (`finite_cohomFp_of_isDemushkin`), so `finite_continuousCohomology_of_isProP`
applies, and the pullback along `SurfaceProP p g ≅ D` is injective
(`injective_map_of_rightInverse`). -/
theorem finite_continuousCohomology_of_continuousMulEquiv_surfaceProP {p g : ℕ} [Fact p.Prime]
    {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
    (hg : 1 ≤ g) (e : D ≃ₜ* SurfaceProP p g) (A : Type) [AddCommGroup A] [TopologicalSpace A]
    [DiscreteTopology A] [DistribMulAction D A] [ContinuousSMul D A] [Finite A] (b : ℕ) :
    Finite (continuousCohomology b (ofDiscreteModule ℤ D A)) := by
  have hD : IsDemushkin p (SurfaceProP p g) :=
    isDemushkin_presentedProP_demushkinWordNeTwo (even_two_mul g) (by omega) (dvd_zero p)
  have : Infinite (SurfaceProP p g) := infinite_surfaceProP hg
  have : Finite (cohomFp p (SurfaceProP p g) b) := finite_cohomFp_of_isDemushkin hD b
  let φ : SurfaceProP p g →ₜ* D := (e.symm : SurfaceProP p g →ₜ* D)
  let ψ : D →ₜ* SurfaceProP p g := (e : D →ₜ* SurfaceProP p g)
  have hφψ : ∀ x, φ (ψ x) = x := e.symm_apply_apply
  let X := ofDiscreteModule ℤ D A
  have hX : IsSmoothDiscrete ℤ X :=
    (isSmoothDiscrete_iff_continuousSMul X).mpr (inferInstanceAs (ContinuousSMul _ A))
  have hinj := injective_map_of_rightInverse φ ψ hφψ X hX b
  let _ : DistribMulAction (SurfaceProP p g) A :=
    DistribMulAction.compHom A (φ : SurfaceProP p g →* D)
  have : ContinuousSMul (SurfaceProP p g) A := ⟨by
    change Continuous fun x : SurfaceProP p g × A ↦ φ x.1 • x.2
    exact continuous_smul.comp ((φ.continuous.comp continuous_fst).prodMk continuous_snd)⟩
  have : Finite (continuousCohomology b (TopRep.res (φ : SurfaceProP p g →* D) X)) :=
    finite_continuousCohomology_of_isProP hD.isProP b A
  exact Finite.of_injective _ hinj

/-- **Open subgroups of `Δ` have finite cohomology with finite coefficients**, for a curve of genus
`g ≥ 1`: `Δ ≅ SurfaceProP p g` (`nonempty_continuousMulEquiv_geomProP`,
`finite_continuousCohomology_of_continuousMulEquiv_surfaceProP`), and Shapiro's lemma
(`finite_continuousCohomology_of_isOpen`). -/
theorem finite_continuousCohomology_geomProP_of_isOpen {K F : Type} [Field K] [Field F]
    [Algebra K F] [CharZero K] (hF : IsCurveFunctionField K F) (hg : 1 ≤ genus K F) (p : ℕ)
    [Fact p.Prime] (V : Subgroup (GeomProP K F p)) (hV : IsOpen (V : Set (GeomProP K F p)))
    (A : Type) [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction V A]
    [ContinuousSMul V A] [Finite A] (b : ℕ) :
    Finite (continuousCohomology b (ofDiscreteModule ℤ V A)) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨e⟩ := nonempty_continuousMulEquiv_geomProP hF p
  exact finite_continuousCohomology_of_isOpen
    (fun B _ _ _ _ _ _ a ↦ finite_continuousCohomology_of_continuousMulEquiv_surfaceProP hg e B a)
    V hV A b

section Local

variable (ℓ : ℕ) [Fact ℓ.Prime] (k : Type) [Field k] [Algebra ℚ_[ℓ] k] [FiniteDimensional ℚ_[ℓ] k]

include ℓ in
/-- **Open subgroups of `G_k` have finite cohomology with finite coefficients**, for `k` a finite
extension of `ℚ_ℓ`: Tate's finiteness theorem (`Standard.finite_continuousCohomology_padic`) and
Shapiro's lemma (`finite_continuousCohomology_of_isOpen`). -/
theorem finite_continuousCohomology_absoluteGaloisGroup_of_isOpen
    (H : Subgroup (Field.absoluteGaloisGroup k))
    (hH : IsOpen (H : Set (Field.absoluteGaloisGroup k))) (B : Type) [AddCommGroup B]
    [TopologicalSpace B] [DiscreteTopology B] [DistribMulAction H B] [ContinuousSMul H B]
    [Finite B] (a : ℕ) :
    Finite (continuousCohomology a (ofDiscreteModule ℤ H B)) := by
  have : CompactSpace (Field.absoluteGaloisGroup k) :=
    inferInstanceAs (CompactSpace Gal(AlgebraicClosure k/k))
  have : TotallyDisconnectedSpace (Field.absoluteGaloisGroup k) :=
    inferInstanceAs (TotallyDisconnectedSpace Gal(AlgebraicClosure k/k))
  refine finite_continuousCohomology_of_isOpen (fun C _ _ _ _ _ _ a ↦ ?_) H hH B a
  exact Standard.finite_continuousCohomology_padic ℓ k _
    { finite := inferInstanceAs (Finite C)
      discrete := inferInstanceAs (DiscreteTopology C)
      continuous_action := by
        change Continuous fun x : Field.absoluteGaloisGroup k × C ↦ x.1 • x.2
        exact continuous_smul } a

include ℓ in
/-- **Closed subgroups of `G_k` have `cd_p ≤ 2`**, for `k` a finite extension of `ℚ_ℓ`
(`Standard.local_cohomologicalDimensionAt_le_two`, `CohomologicalDimensionLE.of_isClosed`). -/
theorem cohomologicalDimensionLE_absoluteGaloisGroup_of_isClosed (p : ℕ) [Fact p.Prime]
    (H : Subgroup (Field.absoluteGaloisGroup k))
    (hH : IsClosed (H : Set (Field.absoluteGaloisGroup k))) :
    CohomologicalDimensionLE.{0} p H 2 := by
  have : CompactSpace (Field.absoluteGaloisGroup k) :=
    inferInstanceAs (CompactSpace Gal(AlgebraicClosure k/k))
  have : TotallyDisconnectedSpace (Field.absoluteGaloisGroup k) :=
    inferInstanceAs (TotallyDisconnectedSpace Gal(AlgebraicClosure k/k))
  have hcd : CohomologicalDimensionLE.{0} p (Field.absoluteGaloisGroup k) 2 := by
    let := TauCeti.finiteExtensionValuativeRel ℚ_[ℓ] k
    let := TauCeti.finiteExtensionNormedFieldTopology ℚ_[ℓ] k
    have := TauCeti.finiteExtension_isNonarchimedeanLocalField ℚ_[ℓ] k
    have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[ℓ] k).injective
    exact (cohomologicalDimensionAt_le_iff p _ 2).mp (local_cohomologicalDimensionAt_le_two k p)
  exact hcd.of_isClosed hH

end Local

end SectionConjecture

end
