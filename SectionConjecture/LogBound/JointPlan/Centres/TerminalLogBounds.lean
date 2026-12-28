import SectionConjecture.LogBound.JointPlan.Centres.SampledLogBounds
import SectionConjecture.LogBound.JointPlan.Centres.TerminalValues

/-!
# The terminal shutter preserves the sampled logarithm bound

At a marked endpoint the logarithm is prescribed independently of the
other slots. Elsewhere replacing a slot by one sets its principal
logarithm to zero, so the same cutoff works on both legs.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.FactorialColumns

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Groups
open Filter Scales Coding

theorem chosen_log_norm_le {S : MarkedWires.Shape} {h d R : ℕ} {J : Ranks.Hodge h d R}
    (A : HodgeData S J) (z : Fin h → ℂ) {y y' : A.outputVariables.α → ℂˣ}
    (change : ∀ i, y' i = y i ∨ y' i = 1) (i : A.outputVariables.α) :
    ‖A.chosenOutputLog y' z i‖ ≤ ‖A.chosenOutputLog y z i‖ := by
  by_cases hi : ∃ j, A.endpointSlot j = i
  · obtain ⟨j, rfl⟩ := hi
    have eq := mul_left_cancel₀ tatePeriod_ne_zero
      ((A.chosenOutputLog_endpoint y' z j).trans (A.chosenOutputLog_endpoint y z j).symm)
    rw [eq]
  · unfold HodgeData.chosenOutputLog
    rw [Function.extend_apply' _ _ _ hi, Function.extend_apply' _ _ _ hi]
    rcases change i with eq | eq
    · rw [eq]
    · rw [eq]
      simp
      exact div_nonneg (norm_nonneg _) (norm_nonneg _)

variable (B : Band) (q : Nat.Primes) (m : ℕ)

set_option maxHeartbeats 400000 in
/-- Same inputs as `eventually_sampled_logs` at the final endpoint,
including the marked logarithms and the actual powered time. -/
theorem eventually_terminal_logs {G H : Hall} (r : Pass G H) {h : ℕ}
    (z : Fin h → C(H.Mark, ℂ)) {U : Set G.Mark} (comp : IsCompact U)
    {R : ℕ} (hR : 0 < R) {F : Type} [Field F] [NumberField F] (β : F) (hβ : β ≠ 0) :
    ∀ᶠ k : ℕ in atTop, ∀ e s, B.admits e s → ∀ v ∈ U,
      ∀ {S : MarkedWires.Shape} {d : ℕ} {J : Ranks.Hodge h d R}
        (T W : FI) (a : HodgeData S J) (ι : a.jets.equationGenerators.α ↪ T.α),
      let A := onColumns T W a ι
      let K := Real.exp ((k : ℝ) ^ s)
      ∀ {arc : Bool} (p : Location A arc) (hx : ∀ i, p.point i ≠ 0)
        (τ : F →ₐ[ℚ] ℂ) (u : ℂˣ), ‖u.val‖ = Real.exp (-((k : ℝ) ^ s)) →
        (‖p.theta‖ ≤ K ∧ ‖p.theta⁻¹‖ ≤ K) →
        (∀ i, ‖p.point i‖ ≤ K ∧ ‖(p.point i)⁻¹‖ ≤ K) →
        let y := terminalValues arc
          (sampledValues B q m k p hx (Units.mk0 (τ β) ((map_ne_zero τ).mpr hβ)) u)
        let L := A.chosenOutputLog y (fun j => z j (r.lift v))
        (∀ i, unitBound K (y i)) ∧ ‖(y (.inr 2)).val‖ ≤ 1 ∧
        ∀ i, ‖L i‖ ≤ (k : ℝ) ^ 2 := by
  filter_upwards [eventually_sampled_logs B q m r z comp hR β hβ] with k estimate
  intro e s hadm v hv S d J T W a ι A K arc p hx τ u hu ht hp y L
  obtain ⟨slots, ramp, logs⟩ := estimate e s hadm v hv T W a ι p hx τ u hu ht hp
  let w := sampledValues B q m k p hx (Units.mk0 (τ β) ((map_ne_zero τ).mpr hβ)) u
  have one : 1 ≤ K := Real.one_le_exp (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  refine ⟨terminalValues_bound arc w one slots, ramp, fun i => ?_⟩
  exact (chosen_log_norm_le A (fun j => z j (r.lift v)) (y := w) (y' := y)
    (terminalValues_cases arc w) i).trans (logs i)

end SectionConjecture.LogBound.JointPlan.Centres.FactorialColumns
