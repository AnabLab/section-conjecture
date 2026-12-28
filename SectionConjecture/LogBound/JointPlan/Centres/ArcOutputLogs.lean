import SectionConjecture.LogBound.JointPlan.Centres.OutputLogBounds
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.MarkedBase

/-!
# Compact bounds for the marked logarithms of an arc

The endpoint logarithms are continuous on the marked window. For the
extension with unit entries elsewhere this already bounds every output
logarithm, independently of the remaining coordinates and their number.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.FactorialColumns

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Filter

variable {G H : Hall} (r : Pass G H) {h : ℕ} (z : Fin h → C(H.Mark, ℂ))
    {U : Set G.Mark} (comp : IsCompact U)

include comp in
theorem eventually_marked_logs :
    ∀ᶠ k : ℕ in atTop, ∀ v ∈ U, ∀ j, ‖z j (r.lift v)‖ ≤ (k : ℝ) := by
  let f : G.Mark → Fin h → ℂ := fun v j => z j (r.lift v)
  have cont : Continuous f := continuous_pi fun j => (z j).continuous.comp r.lift.continuous
  obtain ⟨C, bound⟩ := comp.exists_bound_of_continuousOn cont.continuousOn
  have hn : Tendsto (fun i : ℕ => (i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hn.eventually (eventually_ge_atTop C)] with k hk
  intro v hv j
  exact (norm_le_pi_norm (f v) j).trans ((bound v hv).trans hk)

include comp in
/-- A quantitative replacement for the endpoint-only choice `arc_units`.
The same tuple works for all marked returns on the compact set. -/
theorem compact_arc_units :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧
      ∀ {S : MarkedWires.Shape} {d R : ℕ} {J : Ranks.Hodge h d R}
        (A : HodgeData S J) (x : Fin h → ℂ), (∀ j, x j ≠ 0) →
      ∃ y : A.outputVariables.α → ℂˣ, (∀ j, x j = (y (A.endpointSlot j)).val) ∧
        ∀ v ∈ U, ∀ i, ‖A.chosenOutputLog y (fun j => z j (r.lift v)) i‖ ≤ C₀ := by
  let f : G.Mark → Fin h → ℂ := fun v j => z j (r.lift v) / tatePeriod
  have cont : Continuous f := continuous_pi fun j =>
    ((z j).continuous.comp r.lift.continuous).div_const _
  obtain ⟨C₀, bound⟩ := comp.exists_bound_of_continuousOn cont.continuousOn
  refine ⟨max 0 C₀, le_max_left _ _, ?_⟩
  intro S d R J A x hx
  have inj : Function.Injective A.endpointSlot := by
    intro i j he
    exact Sum.inl.inj (A.jets.torusAndLie.injective (Sum.inl.inj (A.outputCoordinates.injective he)))
  let X := fun j => Units.mk0 (x j) (hx j)
  refine ⟨Function.extend A.endpointSlot X 1, fun j => ?_, ?_⟩
  · rw [inj.extend_apply]
    rfl
  · intro v hv i
    unfold HodgeData.chosenOutputLog
    by_cases hi : ∃ j, A.endpointSlot j = i
    · obtain ⟨j, rfl⟩ := hi
      rw [inj.extend_apply]
      exact (norm_le_pi_norm (f v) j).trans ((bound v hv).trans (le_max_right _ _))
    · rw [Function.extend_apply' _ _ _ hi, Function.extend_apply' _ _ _ hi]
      simpa using (le_max_left (0 : ℝ) C₀)

end SectionConjecture.LogBound.JointPlan.Centres.FactorialColumns
