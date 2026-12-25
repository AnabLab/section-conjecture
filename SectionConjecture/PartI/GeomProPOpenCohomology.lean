import SectionConjecture.PartI.OuterPullbackFinite
import SectionConjecture.Ported.TauCeti.LocalCohomology.Transport
import SectionConjecture.Standard.HochschildSerreCorner
import SectionConjecture.Standard.HochschildSerreCupRational

/-!
# Cohomology of an open subgroup of `Δ`

For a curve of genus `g ≥ 1`, `Δ = GeomProP K F p` is isomorphic to the pro-`p` surface group
`SurfaceProP p g`, an infinite Demushkin group (draft §5, splitglobal.tex l.338–346, "the trace of
the open pro-`p` surface group").

* `cohomologicalDimensionLE_geomProP`: `cd_p Δ ≤ 2`, hence `cd_p V ≤ 2` for every closed subgroup
  `V` (`cohomologicalDimensionLE_of_isClosed_geomProP`).
* `finite_continuousCohomology_geomProP`: `Hᵇ(Δ, M)` is finite for finite discrete `M`, hence so is
  `Hᵇ(V, M)` for `V` open, by Shapiro's lemma (`finite_continuousCohomology_of_isOpen_geomProP`).

These are the hypotheses on the kernel `Δ_U = Δ ∩ U` of `U → G_L`, for `U` open in `Π_v`, in
`Standard.rat_cup_inflation_ne_zero_of_restriction_ne_zero`.
-/

namespace SectionConjecture

open CategoryTheory TauCeti PartI

variable {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F] (p : ℕ) [Fact p.Prime]

/-- **`cd_p Δ ≤ 2`** for genus `g ≥ 1`: `Δ ≅ SurfaceProP p g`
(`nonempty_continuousMulEquiv_geomProP`) is an infinite Demushkin group
(`isDemushkin_presentedProP_demushkinWordNeTwo`, `infinite_surfaceProP`), of
`cd_p = 2` (`IsDemushkin.cohomologicalDimensionAt_eq_two`). -/
theorem cohomologicalDimensionLE_geomProP (hF : IsCurveFunctionField K F) (hg : 1 ≤ genus K F) :
    CohomologicalDimensionLE.{0} p (GeomProP K F p) 2 := by
  have : CharZero K := (RingHom.charZero_iff (algebraMap K F).injective).2 inferInstance
  obtain ⟨e⟩ := nonempty_continuousMulEquiv_geomProP hF p
  have hD : IsDemushkin p (SurfaceProP p (genus K F)) :=
    isDemushkin_presentedProP_demushkinWordNeTwo (even_two_mul _) (by omega) (dvd_zero p)
  have : Infinite (SurfaceProP p (genus K F)) := infinite_surfaceProP hg
  have hcd : CohomologicalDimensionLE.{0} p (SurfaceProP p (genus K F)) 2 :=
    (cohomologicalDimensionAt_le_iff p _ 2).1
      (by rw [hD.cohomologicalDimensionAt_eq_two]; norm_num)
  exact hcd.of_continuousMulEquiv e

/-- **`cd_p V ≤ 2`** for a closed subgroup `V` of `Δ`, genus `g ≥ 1`
(`cohomologicalDimensionLE_geomProP`, `CohomologicalDimensionLE.of_isClosed`). -/
theorem cohomologicalDimensionLE_of_isClosed_geomProP (hF : IsCurveFunctionField K F)
    (hg : 1 ≤ genus K F) (V : Subgroup (GeomProP K F p))
    (hV : IsClosed (V : Set (GeomProP K F p))) :
    CohomologicalDimensionLE.{0} p V 2 :=
  (cohomologicalDimensionLE_geomProP p hF hg).of_isClosed hV

/-- **`Δ` has finite cohomology with finite coefficients**, for genus `g ≥ 1`: the pullback along
`SurfaceProP p g ≅ Δ` is injective (`injective_map_of_rightInverse`), and the cohomology of the
Demushkin group `SurfaceProP p g` with finite coefficients is finite
(`finite_cohomFp_of_isDemushkin`, `finite_continuousCohomology_of_isProP`). -/
theorem finite_continuousCohomology_geomProP (hF : IsCurveFunctionField K F) (hg : 1 ≤ genus K F)
    (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction (GeomProP K F p) M] [ContinuousSMul (GeomProP K F p) M] [Finite M]
    (b : ℕ) :
    Finite (continuousCohomology b (ofDiscreteModule ℤ (GeomProP K F p) M)) := by
  have : CharZero K := (RingHom.charZero_iff (algebraMap K F).injective).2 inferInstance
  obtain ⟨e⟩ := nonempty_continuousMulEquiv_geomProP hF p
  have hD : IsDemushkin p (SurfaceProP p (genus K F)) :=
    isDemushkin_presentedProP_demushkinWordNeTwo (even_two_mul _) (by omega) (dvd_zero p)
  have : Infinite (SurfaceProP p (genus K F)) := infinite_surfaceProP hg
  have : Finite (cohomFp p (SurfaceProP p (genus K F)) b) := finite_cohomFp_of_isDemushkin hD b
  let φ : SurfaceProP p (genus K F) →ₜ* GeomProP K F p := e.symm
  let ψ : GeomProP K F p →ₜ* SurfaceProP p (genus K F) := e
  have hφψ : ∀ x, φ (ψ x) = x := e.symm_apply_apply
  let X := ofDiscreteModule ℤ (GeomProP K F p) M
  have hX : IsSmoothDiscrete ℤ X :=
    (isSmoothDiscrete_iff_continuousSMul X).mpr (inferInstanceAs (ContinuousSMul _ M))
  have hinj := injective_map_of_rightInverse φ ψ hφψ X hX b
  let _ : DistribMulAction (SurfaceProP p (genus K F)) M :=
    DistribMulAction.compHom M (φ : SurfaceProP p (genus K F) →* GeomProP K F p)
  have : ContinuousSMul (SurfaceProP p (genus K F)) M := ⟨by
    change Continuous fun x : SurfaceProP p (genus K F) × M ↦ φ x.1 • x.2
    exact continuous_smul.comp ((φ.continuous.comp continuous_fst).prodMk continuous_snd)⟩
  have : Finite (continuousCohomology b
      (TopRep.res (φ : SurfaceProP p (genus K F) →* GeomProP K F p) X)) :=
    finite_continuousCohomology_of_isProP hD.isProP b M
  exact Finite.of_injective _ hinj

/-- **An open subgroup `V` of `Δ` has finite cohomology with finite coefficients**, for genus
`g ≥ 1`: `Hᵇ(V, M) ≅ Hᵇ(Δ, Coind_V^Δ M)` (`ContinuousCohomology.shapiroIso`), and
`Coind_V^Δ M` is finite (`finite_continuousCohomology_geomProP`). -/
theorem finite_continuousCohomology_of_isOpen_geomProP (hF : IsCurveFunctionField K F)
    (hg : 1 ≤ genus K F) (V : Subgroup (GeomProP K F p)) (hV : IsOpen (V : Set (GeomProP K F p)))
    (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction V M] [ContinuousSMul V M] [Finite M] (b : ℕ) :
    Finite (continuousCohomology b (ofDiscreteModule ℤ V M)) := by
  have := Subgroup.quotient_finite_of_isOpen V hV
  have : V.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have := finite_continuousCohomology_geomProP p hF hg (DiscreteCoind (GeomProP K F p) V M) b
  exact Finite.of_equiv _ (ContinuousCohomology.shapiroIso V (V.isClosed_of_isOpen hV) M
    b).toContinuousLinearEquiv.toEquiv

end SectionConjecture
