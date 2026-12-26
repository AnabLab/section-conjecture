import SectionConjecture.LogBound.EndpointFlags.ScalarToward

/-!
# Reading the ordinary steps of a receiver run

Proof-OrdinaryRun §9. The visits use cutoff one and empty code.
The last step uses the shared code and the selected cutoff.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.ReceiverRamp

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds Groups
open OAI.NumberTheory.Transcendence.PadicSchanuel
open Polylogarithm TorusActions TorusCovariance TerminalFrames LocalWeights
open LocalWeights.UltrametricAbsoluteValue MarkedWires EndpointFlags
open scoped Classical

variable {S : Polylogarithm.Shape} {Z : Systems} {I : Type} [Fintype I] [DecidableEq I]
  {d₀ : ℕ} {b : RegisterMatch.Layout Z S I d₀} {G : Region} [HasFullValueGroup]
  {i : S.Q} {c : b.shape.Code} (w : ScalarRun.Toward b G c i)

theorem pure_step (k : Fin w.q) :
    w.run.axis k = w.e k ∧ w.run.code k = 0 ∧ w.run.D k = 1 := by
  simp only [ScalarRun.Toward.run, ScalarRun.toward, ScalarRun.ofSteps,
    ScalarStep.toward_lt_w _ _ _ _ _ _ _ _ _ _ _ k.isLt]
  split
  · rename_i he
    exact ⟨he.symm, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩

theorem last_step :
    w.run.axis w.q = w.a₀ ∧ w.run.code w.q = w.c ∧ w.run.D w.q = w.D := by
  simp only [ScalarRun.Toward.run, ScalarRun.toward, ScalarRun.ofSteps, ScalarStep.toward_q]
  exact ⟨rfl, rfl, rfl⟩

end
end SectionConjecture.LogBound.ReceiverRamp
