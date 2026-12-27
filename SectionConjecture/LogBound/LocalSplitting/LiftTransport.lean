import SectionConjecture.LogBound.LocalSplitting.WitnessTransport
import SectionConjecture.LogBound.TraceCharts.TransportReading
import SectionConjecture.LogBound.MovingGates.CommonChange

/-!
# Conjugating the plugged base coordinates

Trperiod 982–1013. The Taylor lifts at the two conjugate points can be
chosen independently. Their substituted readings agree on the chart.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.LocalSplitting.Receiver.Lift

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds VolumeComparison Puiseux
open MovingGates MarkedCharts
open scoped Classical

variable {k R I Z J : Type} [CommRing k] [CommRing R] [Algebra (MvPolynomial I k) R]
  [Algebra.FormallyUnramified (MvPolynomial I k) R]
  [Fintype Z] [Fintype J] {q q' : R →+* qbar} {η : I → Option Z}
  {d : Axes J} {E E' : IntermediateField ℚ qbar}
  (g : qbar →+* qbar) (l : Lift k q η) (l' : Lift k q' η)
  (hq : q' = g.comp q) {S : Bottom} (W : Coords S) (π : S.A →+* R)

include hq in
theorem plugChange (u : Axes.Inputs d E Z) (v : Axes.Inputs d E' Z)
    (hv : ∀ i, v.val i = up g (u.val i)) :
    CoeffChange g (u.plug (l.increments W π)) (v.plug (l'.increments W π)) := by
  subst q'
  have hsub : v.subst = (u.transport g).subst := by
    cases v with
    | mk val valid =>
      have hval : val = fun i => up g (u.val i) := funext hv
      subst val
      rfl
  refine ⟨rfl, rfl, ?_⟩
  rintro (_ | i) hj
  · exact absurd rfl ((Axes.mem_moved W _).mp hj).1
  have hread : l'.read v (π (W.u i)) = up g (l.read u (π (W.u i))) := by
    change v.subst.run (l'.series _) = _
    rw [hsub]
    exact read_transport u g l l' (π (W.u i))
  rw [← l'.plug_series W π v i, ← l.plug_series W π u i, map_add, up_C] at hread
  exact add_right_cancel hread

include hq in
theorem commonChange (E E' : IntermediateField ℚ qbar)
    (e : J → ℕ+) (δ : Z → J) (hd : ∀ i, δ i ∈ d.free) :
    CoeffChange g ((Axes.common E e δ hd).plug (l.increments W π))
      ((Axes.common E' e δ hd).plug (l'.increments W π)) := by
  apply plugChange g l l' hq W π
  intro i
  change Axes.power e (δ i) = up g (Axes.power e (δ i))
  rw [Axes.power, up_sew, map_pow (MvPowerSeries.map g), MvPowerSeries.map_X]

end SectionConjecture.LogBound.LocalSplitting.Receiver.Lift
