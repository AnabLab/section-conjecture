import SectionConjecture.LogBound.GeneratingLine.RegularLine
import SectionConjecture.LogBound.GeneratingLine.Clearance
import SectionConjecture.LogBound.SeedEstimates.RootedSweep

/-!
# One sweep disk for all the arms on a compact horizontal chart

Trmark 155–174 and 249–267. The radius is chosen on the compact set
before either the ordered level or the angles. The coefficient of the
quadratic correction is bounded on the full radial path.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep

open OAI.AlgebraicGeometry.ZilberPink Tangent Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Grid
open Transport.PeriodCalibration Transport.Transit Matrix
open Filter Topology GeneratingLine
open scoped unitInterval Real

variable {F : Type} [Field F] [Algebra F ℂ] {L : Type} [Fintype L]
    {c v : L → F} (Q : Formula c v) (O : VariationTuple)
    (e : ∀ j, Option (O.t j).ι → L)

/-- The radius of the comparison disk is independent of the choice
of path in the compact set and of the root order. -/
theorem uniform_clear (K : Set (L → ℂ)) (compact : IsCompact K)
    (good : ∀ b ∈ K, ∀ j, (fun i => b (e j (some i))) ∈ (O.B j).face.good) :
    ∃ r : ℝ, 0 < r ∧ ∀ {φ s τ} (f : O.RayLift φ s τ) (b : I → L → ℂ),
      Continuous b → (∀ t, b t ∈ K) → ‖Puiseux.q τ‖ ≤ r →
      (∀ j t i, b t (e j (some i)) = (O.a j).line φ s t i) →
      Clear f (fun j t => Q.correction (b t) ((t : ℝ) * Puiseux.q τ) ∘ e j) r := by
  obtain ⟨R, M, pos, hM, _, bound, cont⟩ := Q.uniform_chart K compact
  let proj (j : O.J) (b : L → ℂ) (i : (O.t j).ι) := b (e j (some i))
  have local_good (j) : proj j '' K ⊆ (O.B j).face.good := by
    rintro _ ⟨b, hb, rfl⟩
    exact good b hb j
  choose r hr disk using fun j => clearance (O.B j) (proj j '' K)
    (compact.image (continuous_pi fun _ => continuous_apply _)) (local_good j) M
  have small : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ j, s < r j :=
    eventually_all.mpr fun j => (eventually_lt_nhds (hr j)).filter_mono nhdsWithin_le_nhds
  obtain ⟨ρ, hρ, hR, hs⟩ := ((show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from self_mem_nhdsWithin).and
    (((eventually_lt_nhds pos).filter_mono nhdsWithin_le_nhds).and small)).exists
  refine ⟨ρ, hρ, ?_⟩
  intro φ s τ f b hb mem hw line
  have val (t : I) : ‖((t : ℝ) : ℂ) * Puiseux.q τ‖ ≤ R := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg t.prop.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) t.prop.2).trans (hw.trans hR.le)
  let H (j : O.J) (t : I) := Q.correction (b t) ((t : ℝ) * Puiseux.q τ) ∘ e j
  have fits (z : ℂ) (hz : ‖z‖ ≤ ρ) (j) (t : I) :=
    disk j (proj j (b t)) (Set.mem_image_of_mem _ (mem t)) (Puiseux.q τ) z
      (hw.trans (hs j).le) (hz.trans (hs j).le) t (H j t)
      ((pi_norm_le_iff_of_nonneg hM).mpr
        fun i => (norm_le_pi_norm _ (e j i)).trans (bound _ (mem t) _ (val t)))
  have eq (j t) : proj j (b t) = (O.a j).line φ s t := funext (line j t)
  constructor
  · intro j
    have hc : Continuous (fun t : I => Q.correction (b t) ((t : ℝ) * Puiseux.q τ)) :=
      cont.comp_continuous (hb.prodMk ((Complex.continuous_ofReal.comp
        continuous_subtype_val).mul continuous_const)) fun t =>
          ⟨Set.mem_univ _, Metric.mem_closedBall.mpr (by simpa using val t)⟩
    exact continuous_pi fun i => (continuous_apply (e j i)).comp hc
  · intro z hz j t
    simpa only [eq, point, H] using (fits z hz j t).1
  · intro z hz j t
    exact (fits z hz j t).2

end SectionConjecture.LogBound.SeedEstimates.RootedSweep
