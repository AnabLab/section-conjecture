import SectionConjecture.LogBound.SeedCategory.DetectorLine

/-!
# The two regular arms of a bounded detector

Trperiod 1129–1155. Use only the detector family's own bounded
gauge. Its determinant at the chosen source mark is nonzero.
Both the test and speed axes are available on its open.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Detector

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Transport Period GrowthBounds SeedCategory
open scoped PowerSeries LaurentSeries

variable [Tangent.Current] {X : SystemData} {n : FI} {Y : HodgeEstimate n}
    {H : Hall} {w : DetectorData X Y} {f : Pass H X.X.H}

theorem restricted_frame (h : IsUnit (f.ψ (denominator w))) :
    IsUnit (Y.g.map (f.ψ.comp (w.j.ψ.comp Y.B.base.ψ))) := by
  rw [denominator, RingHom.map_det, RingHom.mapMatrix_apply, ← isUnit_iff_isUnit_det] at h
  exact h

theorem Ray.regular {a : Y.ι} {c : H.A} (r : Ray w f a c)
    (h : IsUnit (f.ψ (denominator w))) : r.Regular := by
  have hu := restricted_frame h
  have ht : IsUnit (Y.g.map (r.line.comp Y.B.base.ψ)) := by
    rw [isUnit_iff_isUnit_det, PowerSeries.isUnit_iff_constantCoeff, RingHom.map_det,
      RingHom.mapMatrix_apply, ← isUnit_iff_isUnit_det]
    change IsUnit (Y.g.map ((PowerSeries.constantCoeff.comp r.line).comp Y.B.base.ψ))
    rw [r.init]
    exact hu
  intro K _ ψ
  exact ⟨ht.map (RingHom.mapMatrix (PowerSeries.map ψ)),
    hu.map (RingHom.mapMatrix (PowerSeries.C.comp ψ))⟩

theorem paired (w : DetectorData X Y) : Paired w := by
  intro H f h c
  obtain ⟨r⟩ := ray w f w.t c
  obtain ⟨s⟩ := ray w f w.u c
  exact ⟨r, s, r.regular h, s.regular h⟩

theorem paired_detectors [HodgeMetric.Rules] (X : SystemData) [Nonempty X.X.n] :
    pairedDetectors X := by
  intro hx gw
  obtain ⟨t,k,h⟩ := fixed_detector X hx gw
  refine ⟨t,k,fun m => ?_⟩
  obtain ⟨n,Y,w,hw,packets⟩ := h m
  refine ⟨n,Y,w,packets,fun x => ?_⟩
  obtain ⟨g,e,he⟩ := hw x
  refine ⟨g,e,he,he.good,he.flower,?_,paired _⟩
  change X.X.H.eval x (g.map (w.j.ψ.comp Y.B.base.ψ)).det ≠ 0
  rw [RingHom.map_det, RingHom.mapMatrix_apply, ← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det]
  change IsUnit (((sheet g).map w.j.ψ).map (X.X.H.eval x))
  rw [w.j.eval_matrix]
  exact he.boundedGauge.unit

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Detector
