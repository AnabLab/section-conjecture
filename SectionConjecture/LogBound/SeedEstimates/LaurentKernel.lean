import SectionConjecture.LogBound.SeedEstimates.Puncture
import SectionConjecture.LogBound.SeedCategory.PivotKernel
import OAI.NumberTheory.Transcendence.Shared.Rank
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.IntegralFrames
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Common kernel columns after clearing denominators

Part 4 of #2721, trmark 95–161 and the Addendum, Proposition `prop:moving` (M3).
The comap step of `Puncture`: one pivot, chosen over the Laurent field, gives analytic
kernel columns whose values span the ordinary kernels near zero and whose Taylor
expansion spans the Laurent kernel. The columns are polynomial in the entries, so they
are formed once over the ring of germs analytic at zero and then evaluated or expanded.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open Filter Topology
open SectionConjecture.LogBound.SeedCategory.Pivot (minor kernelColumns)

/-- The adjugate formula commutes with ring maps (private `map_kernel` in
`SeedCategory.InverseColumns`). -/
private theorem kernelColumns_map {m r S T : Type} [Fintype r] [DecidableEq r] [CommRing S]
    [CommRing T] (σ : S →+* T) (A : Matrix m r S) {k : ℕ} (I : Fin k → m) (J : Fin k → r) :
    (kernelColumns A I J).map σ = kernelColumns (A.map σ) I J := by
  unfold kernelColumns
  have h (D E : Matrix r r S) : (D - E).map σ = D.map σ - E.map σ :=
    Matrix.ext fun _ _ => map_sub σ _ _
  have h' (d : S) : (d • (1 : Matrix r r S)).map σ = σ d • (1 : Matrix r r T) := by
    rw [Matrix.map_smul' _ _ _ (map_mul σ), Matrix.map_one _ σ.map_zero σ.map_one]
  have ha : (A.submatrix I J).adjugate.map σ = ((A.submatrix I J).map σ).adjugate :=
    σ.map_adjugate _
  rw [h, h', SeedCategory.Pivot.map_minor, Matrix.map_mul, Matrix.map_mul, ha]
  simp only [← Matrix.submatrix_map, Matrix.map_one _ σ.map_zero σ.map_one]

/-- One cleared kernel matrix for both calculations. -/
theorem exists_laurent_kernelColumns :
  ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq J] (A : ℂ → Matrix I J ℂ),
    (∀ a b, AnalyticAt ℂ (fun z => A z a b) 0) →
    let k := (laurentMatrix A).rank
    ∃ (r : Fin k → I) (s : Fin k → J),
      let C := fun z => kernelColumns (A z) r s
      minor (laurentMatrix A) r s ≠ 0 ∧
      (∀ a b, AnalyticAt ℂ (fun z => C z a b) 0) ∧
      (∀ᶠ z in 𝓝[≠] (0 : ℂ), minor (A z) r s ≠ 0 ∧
        LinearMap.range (C z).mulVecLin = LinearMap.ker (A z).mulVecLin) ∧
      LinearMap.range (laurentMatrix C).mulVecLin = LinearMap.ker (laurentMatrix A).mulVecLin := by
  intro I J _ _ _ A hA k
  classical
  let S := OAI.NumberTheory.Transcendence.analyticAtSubalgebra (0 : ℂ)
  let Ah : Matrix I J S := Matrix.of fun a b => ⟨fun z => A z a b, hA a b⟩
  let ev (z : ℂ) : S →+* ℂ := (Pi.evalRingHom (fun _ : ℂ => ℂ) z).comp S.val.toRingHom
  let σ : S →+* LaurentSeries ℂ := (algebraMap (PowerSeries ℂ) (LaurentSeries ℂ)).comp
    (OAI.NumberTheory.Transcendence.taylorSeriesHom 0).toRingHom
  have hinj : Function.Injective (algebraMap (PowerSeries ℂ) (LaurentSeries ℂ)) :=
    HahnSeries.ofPowerSeries_injective
  -- A germ whose expansion vanishes is zero near the centre.
  have hzero (f : S) (hf : σ f = 0) : ∀ᶠ z in 𝓝 (0 : ℂ), (f : ℂ → ℂ) z = 0 := by
    have ht : OAI.NumberTheory.Transcendence.taylorSeries 0 f = 0 :=
      hinj (hf.trans (map_zero _).symm)
    exact (OAI.NumberTheory.Transcendence.taylorSeries_eq_zero_iff f.2).mp ht
  have hAz (z : ℂ) : A z = Ah.map (ev z) := rfl
  have hL : laurentMatrix A = Ah.map σ := rfl
  obtain ⟨r, s, hrs⟩ := (Matrix.le_rank_iff_minor (laurentMatrix A) k).mp le_rfl
  have hlow (I' : Fin (k + 1) → I) (J' : Fin (k + 1) → J) :
      minor (laurentMatrix A) I' J' = 0 := by
    by_contra h
    exact Nat.not_succ_le_self _ ((Matrix.le_rank_iff_minor (laurentMatrix A) (k + 1)).mpr
      ⟨I', J', h⟩)
  refine ⟨r, s, ?_⟩
  intro C
  let K := kernelColumns Ah r s
  have hC (a b : J) : (fun z => C z a b) = (K a b : ℂ → ℂ) := by
    funext z
    change kernelColumns (A z) r s a b = _
    rw [hAz z, ← kernelColumns_map]
    rfl
  have hLC : laurentMatrix C = kernelColumns (laurentMatrix A) r s := by
    rw [hL, ← kernelColumns_map]
    refine Matrix.ext fun a b => ?_
    change algebraMap (PowerSeries ℂ) (LaurentSeries ℂ)
      (OAI.NumberTheory.Transcendence.taylorSeries 0 fun z => C z a b) = _
    rw [hC]
    rfl
  have hminor (z : ℂ) {n : ℕ} (I' : Fin n → I) (J' : Fin n → J) :
      minor (A z) I' J' = ((minor Ah I' J' : S) : ℂ → ℂ) z := by
    rw [hAz z, ← SeedCategory.Pivot.map_minor]
    rfl
  refine ⟨hrs, fun a b => hC a b ▸ (K a b).2, ?_, ?_⟩
  · have hσ : σ (minor Ah r s) ≠ 0 := by
      rwa [SeedCategory.Pivot.map_minor, ← hL]
    have hne : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ((minor Ah r s : S) : ℂ → ℂ) z ≠ 0 := by
      refine ((minor Ah r s).2.eventually_eq_zero_or_eventually_ne_zero).resolve_left ?_
      intro h0
      apply hσ
      have ht : OAI.NumberTheory.Transcendence.taylorSeries 0 ((minor Ah r s : S) : ℂ → ℂ) = 0 :=
        (OAI.NumberTheory.Transcendence.taylorSeries_eq_zero_iff (minor Ah r s).2).mpr h0
      change algebraMap (PowerSeries ℂ) (LaurentSeries ℂ)
        (OAI.NumberTheory.Transcendence.taylorSeries 0 (minor Ah r s : S)) = 0
      rw [ht, map_zero]
    have hall : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ p : (Fin (k + 1) → I) × (Fin (k + 1) → J),
        ((minor Ah p.1 p.2 : S) : ℂ → ℂ) z = 0 := by
      refine Filter.eventually_all.mpr fun p => hzero _ ?_
      rw [SeedCategory.Pivot.map_minor, ← hL, hlow]
    filter_upwards [hne, nhdsWithin_le_nhds hall] with z h1 h2
    have hp : minor (A z) r s ≠ 0 := by rwa [hminor]
    refine ⟨hp, SeedCategory.Pivot.range_kernelColumns (A z) r s hp fun I' J' => ?_⟩
    rw [hminor]
    exact h2 (I', J')
  · rw [hLC]
    exact SeedCategory.Pivot.range_kernelColumns _ r s hrs hlow

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
