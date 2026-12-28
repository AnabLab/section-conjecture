import SectionConjecture.LogBound.MarkedCharts.VertexPass

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.MarkedCharts.MarkedChart.RoomLift

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open VolumeComparison Puiseux Arith MovingGates LocalSplitting TraceCharts EndpointBase

/-- An ordinary ticket read on the localized room agrees, on every
frame function, with the constant series of the sampled vertex. -/
theorem ordinary_fibre {S : Bottom} {M : MarkedChart S} {U : Coords S}
    (L : M.RoomLift U) (h : S.c ∉ S.C.holes) (t : L.r.M →+* qbar)
    (ht : ∀ x, t (algebraMap L.r.E L.r.M x) = MvPowerSeries.constantCoeff (L.δ x))
    (f : M.F.A) :
    (TateSeeds.fibre U).run (vertexMarking L f) = HahnSeries.C (t (L.r.take f)) := by
  apply HahnSeries.ext
  funext a
  rw [TateSeeds.fibre_coeff, coeff_vertexMarking, HahnSeries.C_apply]
  by_cases ha : a = 0
  · subst a
    rw [HahnSeries.coeff_single_same, ite_eq_left (Or.inr (by simp))]
    obtain ⟨x, n, hx⟩ := L.r.clear (L.r.take f)
    have hp : L.r.peg = 1 := by simp [Room.peg, notch, h]
    rw [hp, map_one, one_pow, mul_one] at hx
    have hm : L.marking f = RoomEndpoint.series L x :=
      (congrArg L.pass hx).trans (L.pass_algebraMap x)
    rw [hm, hx, ht]
    simpa [RoomEndpoint.series] using coeff_zero_sew (L.δ x)
  · have hn : a () ≠ 0 := fun he => ha (funext fun i => by cases i; exact he)
    rw [HahnSeries.coeff_single_of_ne ha, ite_eq_right (by simp [h, hn])]

end SectionConjecture.LogBound.MarkedCharts.MarkedChart.RoomLift
