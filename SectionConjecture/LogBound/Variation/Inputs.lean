import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.ColumnEnergiesProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.Vec.SpeedProofs

/-!
# The two forms of the Hodge grid input

Appendix A, Proposition A.1 (`prop:ucal`), erratum A-1,
step 1 and [A, Theorem G.12]. Verify the pinned statement
of GridInputs at the full range of parameters.
-/

namespace SectionConjecture.LogBound.Variation

noncomputable section

open OAI.NumberTheory.Transcendence
open PeriodBounds Vec Schanuel Schanuel.MovingFlags Schanuel.CAT LimitStates
open SurfaceMetric MumfordTate.Spec MumfordTate.H.VHS
open Filter Topology
open scoped UpperHalfPlane

variable [Digit] {α : Type} {B : Batch α} {t : Therm} {P : PairGauge}
  {K : LogScale B.U} {N : ℕ} {W : Square B t} {T : Filter α}

/-- The two-node family is the ordered pair in the hypothesis
of [A, Theorem G.12]. The convention is false first. -/
theorem pair_eq (W : Square B t) (i j : ℤ × ℤ) (k : α) :
    StateSpace.cfamily (fun b => W.raw (pick i j b) k) = pair (W.raw i k) (W.raw j k) := by
  unfold pair
  congr 1
  funext b
  cases b <;> rfl

omit [Digit] in
/-- Both versions of the pinned input specification. The
pointwise case retains the original asymptotic energy bound
on the ultrafilter. -/
theorem inputs : Vec.GridInputs := by
  intro digit _ α B t P K N W speed core
  constructor
  · refine ⟨K.grows.eventually_ge_atTop 1, fun i hi => (core.good hi).maxwell,
      fun i j hi hj => ?_, fun _ _ hy => core.energy hy⟩
    have hr := core.rate (pick i j) (fun b => by cases b <;> assumption)
    refine ⟨speed (Nat.card Bool), ?_⟩
    filter_upwards [hr] with k hk
    rw [← pair_eq]
    exact hk
  · intro b h ht
    refine ⟨.of_forall ht, fun i hi => .of_forall fun k => h.maxwell i k hi,
      fun i j hi hj => ?_, fun _ _ hy => core.energy hy⟩
    refine ⟨speed (Nat.card Bool), .of_forall fun k => ?_⟩
    rw [← pair_eq]
    exact h.rate (pick i j) k (fun b => by cases b <;> assumption)

end
end SectionConjecture.LogBound.Variation
