import SectionConjecture.LogBound.SeedEstimates.JetOpen
import SectionConjecture.LogBound.JointPlan.Centres.TerminalValues
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PeriodSystem

/-!
# The selected logarithms exponentiate to the sampled slots

The torus units and the chart entries agree at the injective generic
evaluation. This identifies their values at the marked return as well.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.JetChart

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Groups
open PeriodFlags JointPlan.Centres FactorialColumns MvPowerSeries

variable {K : IntermediateField ℚ ℂ} {D : Desk K} {H : Hall}
    {h d R : ℕ} {S : FlagData K h} {t : FrameData S d R}
    (c : JetChart t D) (r : Pass D H) {units : Fin h → H.Aˣ} {z : Fin h → C(H.Mark, ℂ)}
    (hz : ∀ j v, Complex.exp (z j v) = H.eval v (units j))
    (coords : ∀ j, D.val (r.ψ (units j)) = S.y j)
    {sh : MarkedWires.Shape} {J : Ranks.Hodge h d R}

include hz coords in
/-- Applies to the common point as well as the arc. -/
theorem chosen_log_exp (v : D.Mark) (A : HodgeData sh J) (y : A.outputVariables.α → ℂˣ)
    (read : ∀ j, D.eval v (c.entry (.inl j)) = (y (A.endpointSlot j)).val) :
    ∀ i, Complex.exp (tatePeriod * A.chosenOutputLog y (fun j => z j (r.lift v)) i) =
      (y i).val := by
  refine A.chosenOutputLog_exp y (fun j => z j (r.lift v)) ?_
  intro j
  have eq : r.ψ (units j) = c.entry (.inl j) :=
    D.inj ((coords j).trans (c.value (.inl j)).symm)
  rw [hz, r.eval_lift, RingHom.comp_apply, eq, read]

include hz coords in
set_option maxHeartbeats 400000 in
/-- Take x to be the torus part of the reserved sample. The first
conclusion feeds the arc argument of `translated_torus_pair`. Use
`terminal := true` at the final shutter and `false` at the junction. -/
theorem sampled_log_exp (v : D.Mark) (T W : FI) (a : HodgeData sh J)
    (ι : a.jets.equationGenerators.α ↪ T.α)
    (p : Location (onColumns T W a ι) true) (hx : ∀ i, p.point i ≠ 0)
    (B : Scales.Band) (q : Nat.Primes) (m k : ℕ) (b u : ℂˣ) (terminal : Bool)
    (x : Fin h → ℂ) (point : ∀ j, p.point (a.jets.torusAndLie (.inl j)) = x j)
    (η : D.A →+* MvPowerSeries (Fin h) ℂ) (zero : constantCoeff.comp η = D.eval v)
    (chart : ∀ j, η (c.entry (.inl j)) = C (x j) + X j) :
    let A := onColumns T W a ι
    let y := terminalValues terminal (sampledValues B q m k p hx b u)
    (∀ j, x j = (y (A.endpointSlot j)).val) ∧
    ∀ i, Complex.exp (tatePeriod * A.chosenOutputLog y (fun j => z j (r.lift v)) i) =
      (y i).val := by
  intro A y
  have read (j : Fin h) : x j = (y (A.endpointSlot j)).val := (point j).symm
  refine ⟨read, chosen_log_exp c r hz coords v A y ?_⟩
  intro j
  rw [← zero, RingHom.comp_apply, chart, map_add, constantCoeff_C, constantCoeff_X, add_zero, read]

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.JetChart
