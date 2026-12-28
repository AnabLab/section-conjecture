import SectionConjecture.LogBound.SeedEstimates.ClockedTests

/-!
# Both logarithm equations on the nominated extensions

Recover the actual installed tuples from the total test, after any
choice of the witnessing bases. The two point columns, clocks, ramp,
factorial and marked determinations belong to those same tuples.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.DisplayColumns

open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags DigitWindows
open JointPlan.Centres MarkedWires
open FactorialColumns (onColumns torusAt chosenValues sampledValues terminalValues)

set_option maxHeartbeats 400000 in
/-- Read the physical coordinates, the two clocks and both logarithm equations on the selected extensions. -/
theorem clockedTest.logs {V G W : FI} {h d R : ℕ}
    {B : Scales.Band} {q : Nat.Primes} {m k : ℕ} {σ : ℝ} {value u : ℂˣ}
    {c : ℕ} {commonTime arcTime : ℂ} {good : Prop} {U : good → Type}
    {sample : ∀ hi : good, U hi → ℂ} {cb : Fin h → ℂ} {ca : good → Fin h → ℂ}
    {zb za : Fin h → ℂ} {S : MarkedWires.Shape} {J : Ranks.Hodge h d R}
    {A : HodgeData S J} {l : Location A false} {r : Location A true}
    {F : Extension l} {E : Extension r}
    (test : clockedTest V G W h d R B q m k σ value u c commonTime arcTime
      (U := U) sample cb ca zb za A l r F E) :
    ∃ hi : good, HEq r.point (sample hi) ∧
    ∃ (yb ya : A.outputVariables.α → ℂˣ) (ramp factorial : A.outputVariables.α),
      F = torusAt l tatePeriodUnit yb (A.chosenOutputLog yb zb) ramp factorial ∧
      E = torusAt r tatePeriodUnit ya (A.chosenOutputLog ya za) ramp factorial ∧
      (∀ i, Complex.exp (tatePeriod * F.output i) = (yb i).val) ∧
      (∀ i, Complex.exp (tatePeriod * E.output i) = (ya i).val) ∧
      (∀ j, tatePeriod * F.endpoint j = zb j ∧ tatePeriod * E.endpoint j = za j) ∧
      (∀ j, cb j = (yb (A.endpointSlot j)).val ∧ ca hi j = (ya (A.endpointSlot j)).val) ∧
      (∀ i, (yb (A.outputCoordinates (.inl i))).val = l.point i ∧
        (ya (A.outputCoordinates (.inl i))).val = r.point i) ∧
      (yb (A.outputCoordinates (.inr ()))).val = commonTime ∧
      (ya (A.outputCoordinates (.inr ()))).val = arcTime ∧
      yb ramp = u ∧ ya ramp = u ∧ yb factorial = ya factorial := by
  obtain ⟨hi, installed, expb, expa⟩ := test
  cases installed with
  | pair A₀ e fixed l' r' hl hr scales scale tl tr common point norm eb ea clock bound =>
    let A' := onColumns G W A₀ e
    let yb := chosenValues (A := A') B q m k l' hl value u
    let ya := terminalValues true (sampledValues (A := A') B q m k r' hr value u)
    refine ⟨hi, point, yb, ya, .inr 2, .inr 5, rfl, rfl, ?_, ?_, ?_,
      fun j => ⟨eb j, ea j⟩, fun _ => ⟨rfl, rfl⟩, tl, tr, rfl, rfl, ?_⟩
    · exact A'.chosenOutputLog_exp yb zb (fun j => (expb j).trans (eb j))
    · exact A'.chosenOutputLog_exp ya za (fun j => (expa j).trans (ea j))
    · exact fun j => ⟨A'.chosenOutputLog_endpoint yb zb j, A'.chosenOutputLog_endpoint ya za j⟩
    · apply Units.ext
      rfl

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.DisplayColumns
