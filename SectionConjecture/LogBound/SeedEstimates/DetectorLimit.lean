import SectionConjecture.LogBound.SeedEstimates.DetectorPeel
import SectionConjecture.LogBound.SeedCategory.DetectorRegular

/-!
# Specialization of the recovered detector

For M3 the three recovery arrows are applied over the Laurent field. At zero
the active arm then gives the adapted frame of the same marked detector.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Detector

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Transport Period FlagRealization
open FlagInterpolation (push std)

variable [Tangent.Current] {X : SystemData} {n : FI} {Y : HodgeEstimate n}
    {H : Hall} {w : DetectorData X Y} {f : Pass H X.X.H} {i : Starts X}
    {a : Y.ι} {c : H.A}

/-- After recovery and specialization, the original period matrix gives
the Hodge flag of the actual marked fibre. -/
theorem Ray.recovered_center (r : Ray w f a c) (unit : IsUnit (f.ψ (denominator w)))
    (h : Actions w f i) (ad : Y.V.Adapts Y.g Y.e) (epi : w.π.Epi) (mono : i.Mono)
    (p : EmbeddingReturn H) :
    push (shot w f p).P.val (r.recovered i ℂ (H.eval p.y)).sp = (shot w f p).M.F := by
  have reg := r.regular unit
  have ready := (reg ℂ (H.eval p.y)).1
  rw [r.recovered_eq (H.eval p.y) reg h ad epi mono (RingHom.id ℂ) p.y rfl, ready.sp]
  let z := w.j.lift (f.lift p.y)
  have he : (r.active ℂ (H.eval p.y)).G.map PowerSeries.constantCoeff =
      Y.g.map (Y.B.base.pt (Y.B.D.loc z)) := by
    ext k j
    change PowerSeries.constantCoeff
      (PowerSeries.map (H.eval p.y) (r.line (Y.B.base.ψ (Y.g k j)))) =
      Y.B.D.eval (w.j.lift (f.lift p.y)) (Y.B.base.ψ (Y.g k j))
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, Pass.eval_lift, Pass.eval_lift]
    exact congrArg (H.eval p.y) (DFunLike.congr_fun r.init _)
  have hu := ready.unit.map PowerSeries.constantCoeff.mapMatrix
  rw [RingHom.mapMatrix_apply, he] at hu
  rw [he]
  change push (Y.c.P z).val (push (Y.g.map (Y.B.base.pt (Y.B.D.loc z))) (std Y.e)) =
    (Y.c.fiber z).F
  rw [Y.c.F, ad _ hu]

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Detector
