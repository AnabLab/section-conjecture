import SectionConjecture.LogBound.SeedEstimates.UniformTorusPair

/-!
# The conversion estimate on a fixed compact window

The logarithms are pulled back from the panel. A single threshold
works on the entire compact set, before the polynomial lists and
the return are chosen. The exponent and the conversion constant
are exactly those of the common factorial extension.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.FactorialColumns

open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open Filter Scales

variable (B : Band) (q : Nat.Primes) (m : ℕ)

set_option maxHeartbeats 400000 in
/-- The list of point variables may change while the point count is fixed. -/
theorem eventually_marked_factorial {G H : Hall} (r : Pass G H) {h : ℕ}
    (z : Fin h → C(H.Mark, ℂ)) {U : Set G.Mark} (comp : IsCompact U)
    (R : ℕ) {F : Type} [Field F] [NumberField F]
    (β θ : F) (hβ : β ≠ 0) (c : ℕ) (hc : 0 < c) :
    ∀ᶠ k : ℕ in atTop, ∀ e s, B.admits e s →
      ∀ v ∈ U, ∀ {S : MarkedWires.Shape} {d : ℕ} {J : Ranks.Hodge h d R}
        (T W : FI) (a : HodgeData S J) (ι : a.jets.equationGenerators.α ↪ T.α),
      let A := onColumns T W a ι
      ∀ (p : Location A false) (hx : ∀ i, p.point i ≠ 0)
        (τ : F →ₐ[ℚ] ℂ) (u : ℂˣ),
        p.theta = τ θ → p.inputScale = A.scales c →
        OrdinaryAt B k R A.jets.ordinary A.jets.ordinaryEquationColumn A.jets.embedding →
        ‖u.val‖ = Real.exp (-((k : ℝ) ^ s)) →
        let y := chosenValues B q m k p hx (Units.mk0 (τ β) ((map_ne_zero τ).mpr hβ)) u
        let E := torusAt p tatePeriodUnit y (A.chosenOutputLog y (fun j => z j (r.lift v))) (.inr 2) (.inr 5)
        (∀ i, ‖E.output i‖ ≤ (k : ℝ) ^ 2) ∧
        ∃ D : ℝ, Conversion E D ∧
          D ≤ Real.exp (factorialAllowance (Nat.card a.jets.pointVariables.α) R * (k : ℝ) ^ s) := by
  let f : G.Mark → Fin h → ℂ := fun v j => z j (r.lift v)
  have cont : Continuous f := continuous_pi fun j => (z j).continuous.comp r.lift.continuous
  obtain ⟨C, bound⟩ := comp.exists_bound_of_continuousOn cont.continuousOn
  have hn : Tendsto (fun i : ℕ => (i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hn.eventually (eventually_ge_atTop C),
    eventually_chosen_factorial B q m R β θ hβ c hc] with k hk paid
  intro e s hadm v hv S d J T W a ι A p hx τ u hθ hp ordinary hu
  exact paid e s hadm T W a ι p hx τ u (f v) hθ hp ordinary hu
    (fun j => (norm_le_pi_norm (f v) j).trans ((bound v hv).trans hk))

end SectionConjecture.LogBound.JointPlan.Centres.FactorialColumns
