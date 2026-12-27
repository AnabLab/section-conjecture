import SectionConjecture.LogBound.TraceCharts.RoomEndpoint
import SectionConjecture.LogBound.LocalSplitting.TwoCentres
import SectionConjecture.LogBound.TateSeeds.Gate

/-!
# The ramified marking under the actual substitution

Trmark 190–207. The pole in a function on the punctured room is
cleared by a power of the root variable, which the substitution
keeps. Only the unpunctured room functions are evaluated at zero.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.MarkedCharts.MarkedChart.RoomLift

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open VolumeComparison Puiseux Arith MovingGates LocalSplitting TraceCharts
open scoped Classical

variable {S : Bottom} {M : MarkedChart S} {U : Coords S} (L : M.RoomLift U)
local notation "s₀" => TateSeeds.fibre U

/-- Clearing the pole works for every function on the punctured room,
including functions outside the image of the initial torsor. -/
theorem pass_rooted (y : L.r.M) : L.pass y ∈ (s₀).Rooted := by
  have keep : none ∉ (s₀).moved := by simp
  obtain ⟨x, n, _, h⟩ := L.r.sweep y
  have hm : L.pass y * U.zRoot ^ n = sew U.Var qbar (L.δ x) :=
    h (U.baseSeries M.q) U.zRoot L.sew_comp_lift L.pass_algebraMap
  intro i hi a ha
  have hs : 0 ≤ i + Pi.single none (n : ℤ) := by
    by_contra neg
    have hz := coeff_sew_of_not_nonneg (L.δ x) neg
    rw [← hm, U.zRoot_pow, HahnSeries.coeff_mul_single_add, mul_one] at hz
    exact hi hz
  have ne : a ≠ none := fun he => keep (he ▸ ha)
  simpa [ne] using hs a

/-- One homomorphism for the room and the original level. -/
def cuspPass : L.r.M →+* Puiseux Unit qbar :=
  (s₀).hom.comp (L.pass.codRestrict (s₀).Rooted L.pass_rooted)

theorem cuspPass_take (f : M.F.A) :
    L.cuspPass (L.r.take f) = (s₀).run (L.marking f) := rfl

theorem cuspPass_room (x : L.r.E) :
    L.cuspPass (algebraMap L.r.E L.r.M x) = (s₀).run (RoomEndpoint.series L x) :=
  congrArg (fun y => (s₀).run y) (L.pass_algebraMap x)

variable {v : Option Nat.Primes} (ω : qbar →+* completedAt v)

private theorem at_origin (f : Puiseux Unit qbar) (hf : ∀ i ∈ f.support, 0 ≤ i) :
    Absolute ω 0 f ∧ Puiseux.eval ω 0 f = ω (f.coeff 0) := by
  have hz : ∀ i ≠ 0, term ω 0 f i = 0 := by
    intro i hi
    obtain ⟨a, ha⟩ := Function.ne_iff.mp hi
    change i a ≠ 0 at ha
    rw [term, mon, Finset.prod_eq_zero (Finset.mem_univ a), mul_zero]
    exact zero_zpow _ ha
  refine ⟨⟨fun i hi a _ => hf i hi a, ?_⟩, ?_⟩
  · apply summable_of_ne_finset_zero (s := {0})
    intro i hi
    rw [hz i (by simpa using hi), norm_zero]
  · rw [Puiseux.eval, tsum_eq_single 0 hz]
    simp [term]

theorem cuspPass_centre (x : L.r.E) :
    let F := L.cuspPass (algebraMap L.r.E L.r.M x)
    Absolute ω 0 F ∧ Puiseux.eval ω 0 F = ω (MvPowerSeries.constantCoeff (L.δ x)) := by
  rw [L.cuspPass_room]
  have h : ∀ a ∈ (RoomEndpoint.series L x).support, 0 ≤ a := by
    intro a ha
    by_contra hn
    exact ha (coeff_sew_of_not_nonneg (L.δ x) hn)
  obtain ⟨ha, he⟩ := at_origin ω _ (run_support_nonneg (s₀) h)
  refine ⟨ha, he.trans (congrArg ω ?_)⟩
  rw [coeff_run_zero]
  exact coeff_zero_sew _

end SectionConjecture.LogBound.MarkedCharts.MarkedChart.RoomLift
