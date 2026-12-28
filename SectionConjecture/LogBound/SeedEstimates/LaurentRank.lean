import SectionConjecture.LogBound.SeedEstimates.Puncture
import SectionConjecture.LogBound.SeedCategory.PivotKernel
import OAI.NumberTheory.Transcendence.Shared.Rank
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.IntegralFrames
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Analytic rank near zero and the Laurent rank

Part 4 of #2721, trmark 95–161 and the Addendum, Proposition `prop:moving` (M3).
The rank test of `CommonColumns.step`: on a punctured disk around zero, the rank of an
analytic matrix equals the rank of its Taylor expansion over the Laurent field. Minors are
formed once over the ring of germs analytic at zero, then evaluated or expanded.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open Filter Topology

/-- Rank on a punctured disk. -/
theorem eventually_rank_laurentMatrix :
  ∀ {I J : Type} [Fintype I] [Fintype J] (A : ℂ → Matrix I J ℂ),
    (∀ a b, AnalyticAt ℂ (fun z => A z a b) 0) →
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), (A z).rank = (laurentMatrix A).rank := by
  intro I J _ _ A hA
  classical
  let S := OAI.NumberTheory.Transcendence.analyticAtSubalgebra (0 : ℂ)
  let Ah : Matrix I J S := Matrix.of fun a b => ⟨fun z => A z a b, hA a b⟩
  let ev (z : ℂ) : S →+* ℂ := (Pi.evalRingHom (fun _ : ℂ => ℂ) z).comp S.val.toRingHom
  let σ : S →+* LaurentSeries ℂ := (algebraMap (PowerSeries ℂ) (LaurentSeries ℂ)).comp
    (OAI.NumberTheory.Transcendence.taylorSeriesHom 0).toRingHom
  have hinj : Function.Injective (algebraMap (PowerSeries ℂ) (LaurentSeries ℂ)) :=
    HahnSeries.ofPowerSeries_injective
  -- A germ is zero near the centre exactly when its expansion vanishes.
  have hzero (f : S) : σ f = 0 ↔ ∀ᶠ z in 𝓝 (0 : ℂ), (f : ℂ → ℂ) z = 0 := by
    refine Iff.trans ?_ (OAI.NumberTheory.Transcendence.taylorSeries_eq_zero_iff f.2)
    exact ⟨fun h => hinj (h.trans (map_zero _).symm), fun h => by
      change algebraMap (PowerSeries ℂ) (LaurentSeries ℂ)
        (OAI.NumberTheory.Transcendence.taylorSeries 0 (f : ℂ → ℂ)) = 0
      rw [h, map_zero]⟩
  -- Minors commute with evaluation and with expansion.
  have hev (z : ℂ) {n : ℕ} (f : Fin n → I) (g : Fin n → J) :
      ((A z).submatrix f g).det = ((Ah.submatrix f g).det : ℂ → ℂ) z := by
    change _ = ev z (Ah.submatrix f g).det
    rw [RingHom.map_det]
    rfl
  have hσ {n : ℕ} (f : Fin n → I) (g : Fin n → J) :
      ((laurentMatrix A).submatrix f g).det = σ (Ah.submatrix f g).det := by
    rw [RingHom.map_det]
    rfl
  set k := (laurentMatrix A).rank
  obtain ⟨f, g, hfg⟩ := (Matrix.le_rank_iff_minor (laurentMatrix A) k).mp le_rfl
  have hne : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ((Ah.submatrix f g).det : ℂ → ℂ) z ≠ 0 := by
    refine ((Ah.submatrix f g).det.2.eventually_eq_zero_or_eventually_ne_zero).resolve_left ?_
    intro h0
    exact hfg ((hσ f g).trans ((hzero _).mpr h0))
  have hall : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ p : (Fin (k + 1) → I) × (Fin (k + 1) → J),
      ((Ah.submatrix p.1 p.2).det : ℂ → ℂ) z = 0 := by
    refine Filter.eventually_all.mpr fun p => (hzero _).mp ?_
    rw [← hσ]
    by_contra h
    exact Nat.not_succ_le_self _ ((Matrix.le_rank_iff_minor (laurentMatrix A) (k + 1)).mpr
      ⟨p.1, p.2, h⟩)
  filter_upwards [hne, nhdsWithin_le_nhds hall] with z h1 h2
  refine le_antisymm ?_ ((Matrix.le_rank_iff_minor (A z) k).mpr ⟨f, g, by rwa [hev]⟩)
  by_contra hlt
  obtain ⟨f', g', h'⟩ := (Matrix.le_rank_iff_minor (A z) (k + 1)).mp (by omega)
  exact h' ((hev z f' g').trans (h2 (f', g')))

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
