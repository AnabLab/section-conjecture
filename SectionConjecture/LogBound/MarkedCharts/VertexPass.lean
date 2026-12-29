import SectionConjecture.LogBound.MarkedCharts.RegularRoot
import SectionConjecture.LogBound.MarkedCharts.CuspRay
import SectionConjecture.LogBound.TraceCharts.VertexMarking

/-!
# One common root direction at ordinary and punctured vertices

At a cusp use the ramified lift. At an ordinary vertex the peg is
one, so the same central value extends to the entire room. In both
cases the restriction to the frame agrees with the sampled vertex.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.MarkedCharts.MarkedChart.RoomLift

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open VolumeComparison Puiseux Arith MovingGates LocalSplitting TraceCharts EndpointBase
open scoped Classical

variable {S : Bottom} {M : MarkedChart S} {U : Coords S} (L : M.RoomLift U)
local notation "s₀" => TateSeeds.fibre U

private def ordinaryPass (h : S.c ∉ S.C.holes) : L.r.M →+* qbar :=
  haveI := L.r.away
  let m := MvPowerSeries.constantCoeff.comp L.δ
  IsLocalization.Away.lift L.r.peg (show IsUnit (m L.r.peg) by simp [Room.peg, notch, h])

private theorem ordinaryPass_room (h : S.c ∉ S.C.holes) (x : L.r.E) :
    L.ordinaryPass h (algebraMap L.r.E L.r.M x) = MvPowerSeries.constantCoeff (L.δ x) := by
  have := L.r.away
  exact IsLocalization.Away.lift_eq L.r.peg (by simp [Room.peg, notch, h]) x

def vertexPass : L.r.M →+* Puiseux Unit qbar :=
  if h : S.c ∈ S.C.holes then L.cuspPass else HahnSeries.C.comp (L.ordinaryPass h)

theorem vertexPass_take (f : M.F.A) :
    L.vertexPass (L.r.take f) = (s₀).run (vertexMarking L f) := by
  rw [vertexPass]
  by_cases h : S.c ∈ S.C.holes
  · rw [dite_eq_left h, L.cuspPass_take]
    congr 1
    exact HahnSeries.ext (funext fun i => by rw [coeff_vertexMarking, ite_eq_left (Or.inl h)])
  rw [dite_eq_right h, RingHom.comp_apply]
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
    rw [hm, hx, L.ordinaryPass_room]
    simpa [RoomEndpoint.series] using (coeff_zero_sew (L.δ x)).symm
  · have hn : a () ≠ 0 := fun he => ha (funext fun i => by cases i; exact he)
    rw [HahnSeries.coeff_single_of_ne ha, ite_eq_right (by simp [h, hn])]

theorem vertexPass_base (x : S.A) :
    L.vertexPass (L.r.take (algebraMap S.C.B M.F.A (algebraMap S.A S.C.B x))) =
      HahnSeries.C (M.q x) := by
  rw [L.vertexPass_take, ← TateSeeds.fibre_base U]
  congr 1
  apply HahnSeries.ext
  funext i
  rw [coeff_vertexMarking, L.isMixed.base]
  split
  · rfl
  · rename_i hh
    exact (Classical.byContradiction fun hn =>
      hh (Or.inr (baseSeries_support U M.q x i hn).2) : (U.baseSeries M.q x).coeff i = 0).symm

theorem vertexPass_centre {v : Option Nat.Primes} (ω : qbar →+* completedAt v) (x : L.r.E) :
    let F := L.vertexPass (algebraMap L.r.E L.r.M x)
    Absolute ω 0 F ∧ Puiseux.eval ω 0 F = ω (MvPowerSeries.constantCoeff (L.δ x)) := by
  rw [vertexPass]
  split
  · exact L.cuspPass_centre ω x
  · rw [RingHom.comp_apply, L.ordinaryPass_room]
    exact ⟨absolute_C _, eval_C _⟩

end SectionConjecture.LogBound.MarkedCharts.MarkedChart.RoomLift
