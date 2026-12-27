import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation.SmoothTrianglesProofs
import SectionConjecture.Standard.GeometricPi1.PathLabel

/-!
# Triangulations of compact Riemann surfaces

A compact Hausdorff space that is a complex manifold of dimension one in the sense of openai/math
has a triangulation (`exists_isTriangulation`), by the triangulation theorem of openai/math.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff
open OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric
open OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy
open OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh

namespace SectionConjecture.Standard.GeometricPi1

variable {M : Type} [TopologicalSpace M]

/-- A retraction of the plane onto the standard triangle. -/
def toPatch : C(ℂ, ℂ) where
  toFun z := ⟨min (max z.re 0) 1, min (max z.im 0) (1 - min (max z.re 0) 1)⟩
  continuous_toFun := by
    have h : Continuous fun z : ℂ ↦ ((min (max z.re 0) 1 : ℝ) : ℂ) +
        ((min (max z.im 0) (1 - min (max z.re 0) 1) : ℝ) : ℂ) * Complex.I := by fun_prop
    exact h.congr fun z ↦ (Complex.mk_eq_add_mul_I _ _).symm

theorem toPatch_mem (z : ℂ) : toPatch z ∈ patch := by
  have h1 : (0 : ℝ) ≤ min (max z.re 0) 1 := le_min (le_max_right _ _) zero_le_one
  have h2 : min (max z.re 0) 1 ≤ (1 : ℝ) := min_le_right _ _
  have h3 : (0 : ℝ) ≤ min (max z.im 0) (1 - min (max z.re 0) 1) :=
    le_min (le_max_right _ _) (sub_nonneg.mpr h2)
  have h4 : min (max z.im 0) (1 - min (max z.re 0) 1) ≤ 1 - min (max z.re 0) 1 := min_le_right _ _
  refine ⟨h1, h3, ?_⟩
  change min (max z.re 0) 1 + min (max z.im 0) (1 - min (max z.re 0) 1) ≤ 1
  linarith

theorem toPatch_of_mem {z : ℂ} (hz : z ∈ patch) : toPatch z = z := by
  obtain ⟨h1, h2, h3⟩ := hz
  have h4 : min (max z.re 0) 1 = z.re := by
    rw [max_eq_left h1, min_eq_left (by linarith)]
  refine Complex.ext h4 ?_
  change min (max z.im 0) (1 - min (max z.re 0) 1) = z.im
  rw [h4, max_eq_left h2, min_eq_left (by linarith)]

/-- The triangulation theorem for compact Riemann surfaces. -/
theorem exists_isTriangulation_of_isSurface [ChartedSpace ℂ M] [IsSurface M] [CompactSpace M] :
    ∃ (ι : Type) (_ : Finite ι) (m : Mesh ι) (P : ι → C(ℂ, M)), IsTriangulation m P := by
  obtain ⟨ι, hι, m, t, f, h⟩ := Triangulation.Blue.holds.get (S := M) univ
    fun x ↦ ⟨Tile.here x, mem_univ _, Tile.mem_here x⟩
  have hc (i : ι) : ContinuousOn (Triangulation.pblue t f i) patch := by
    refine (t i).continuousOn.comp ((f i).continuousOn.mono (h.patch i)) fun z hz ↦ ?_
    exact h.target i ((f i).map_source (h.patch i hz))
  let P (i : ι) : C(ℂ, M) :=
    ⟨fun z ↦ Triangulation.pblue t f i (toPatch z), (hc i).comp_continuous toPatch.continuous
      toPatch_mem⟩
  have hP (i : ι) {z : ℂ} (hz : z ∈ patch) : P i z = Triangulation.pblue t f i z :=
    congrArg (Triangulation.pblue t f i) (toPatch_of_mem hz)
  refine ⟨ι, hι, m, P, ?_, h.realizes.closed, h.neg, fun i z hz w hw hzw ↦ ?_⟩
  · have hp := h.realizes.toPresents
    refine ⟨fun i ↦ (P i).continuous.continuousOn, fun e he s hs ↦ ?_, fun x ↦ ?_,
      fun i z j w hz hw hzw ↦ ?_⟩
    · rw [hP _ (m.side_mem _ hs), hP _ (m.side_mem _ (one_sub_mem hs))]
      exact hp.fits he s hs
    · obtain ⟨i, z, hz, rfl⟩ := hp.surj x
      exact ⟨i, z, hz, hP i hz⟩
    · rw [hP i hz, hP j hw] at hzw
      exact hp.inj hz hw hzw
  · rw [hP i hz, hP i hw] at hzw
    have h1 := (t i).injOn (h.target i ((f i).map_source (h.patch i hz)))
      (h.target i ((f i).map_source (h.patch i hw))) hzw
    exact (f i).injOn (h.patch i hz) (h.patch i hw) h1

/-- The triangulation theorem for compact one-dimensional complex manifolds. -/
theorem exists_isTriangulation [Plots M] [T2Space M] [CompactSpace M] (hM : PureDim M 1) :
    ∃ (ι : Type) (_ : Finite ι) (m : Mesh ι) (P : ι → C(ℂ, M)), IsTriangulation m P := by
  choose e he using hM
  let L : Cn 1 ≃L[ℂ] ℂ := ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ
  let c (x : M) : Chart M ℂ := (e x).trans (Chart.ofCLE L)
  have hc (x : M) : x ∈ (c x).source := by simp [c, he]
  let : ChartedSpace ℂ M :=
    { atlas := range fun x ↦ (c x).toOpenPartialHomeomorph
      chartAt x := (c x).toOpenPartialHomeomorph
      mem_chart_source := hc
      chart_mem_atlas x := ⟨x, rfl⟩ }
  have : IsManifold 𝓘(ℂ) ω M := by
    refine isManifold_of_contDiffOn _ _ _ ?_
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
      Function.id_comp, preimage_id, range_id, inter_univ]
    intro z hz
    have h1 : RegAt .hol ((c x).symm.trans (c y)) z := RegChart.regAt _ hz
    exact h1.analyticAt.contDiffAt.contDiffWithinAt
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact ℂ M
  have : IsSurface M := { }
  exact exists_isTriangulation_of_isSurface

end SectionConjecture.Standard.GeometricPi1
