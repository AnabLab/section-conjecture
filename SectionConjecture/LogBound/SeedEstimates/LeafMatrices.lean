import SectionConjecture.LogBound.SeedCategory.RayCharts

/-!
# The two ordinary series matrices of a detector input

Use a single choice over the gauge open before taking any marked
evaluations. Both matrices specialize to the exact transports of
the two arms, including a zero slope on the active arm.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Detector

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Transport Period GrowthBounds SeedCategory GenericArcs Pivot
open scoped Classical PowerSeries

variable [Tangent.Current] {X : SystemData} {n : FI} {Y : HodgeEstimate n}
    {H : Hall} {w : DetectorData X Y} {f : Pass H X.X.H} {a : Y.ι} {c : H.A}
    (r : Ray w f a c)

/-- The matrices are over the base itself. Their specialization law
is valid also for maps with a kernel. -/
theorem Ray.series_pair (adapt : Y.V.Adapts Y.g Y.e) (unit : IsUnit (f.ψ (denominator w))) :
    ∃ A B : Matrix n n H.A⟦X⟧, IsUnit A ∧ IsUnit B ∧
      ∀ {K : Type} [Field K] (ψ : H.A →+* K),
        (r.active K ψ).M = A.map (PowerSeries.map ψ) ∧
        (idle w f K ψ).M = B.map (PowerSeries.map ψ) := by
  obtain ⟨q⟩ := Formula.nonempty (actualGauge (w := w) (f := f) adapt unit)
  rw [r.active_face adapt unit q, idle_face adapt unit q a]
  let g := actualGauge (w := w) (f := f) adapt unit
  have arm (s : H.A) := chartArc_matrix (g.f ∘ Y.B.face.X) a s
    q.Pg q.Qg (q.Pω a) (q.Qω a) Y.e (q.units a) ((q.frame.matrix_at g.f).symm ▸ g.unit)
  obtain ⟨A,hA,h₁⟩ := arm c
  obtain ⟨B,hB,h₂⟩ := arm 0
  exact ⟨A,B,hA,hB,fun {K} _ ψ => ⟨(h₁ ψ).1,(h₂ ψ).1⟩⟩

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Detector
