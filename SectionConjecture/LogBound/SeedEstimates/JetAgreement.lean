import SectionConjecture.LogBound.SeedEstimates.PlanColumns
import SectionConjecture.LogBound.SeedEstimates.JetOpen
import SectionConjecture.LogBound.SeedCategory.CompareColumns

/-!
# One open for the central plan and the geometric jet

The two flags agree at the generic point. Use the finite column tests
for both families before cancelling the constant Laurent extension.
The resulting denominator works at every step and over every field.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Transport SeedCategory.Pivot PeriodFlags
open scoped LaurentSeries

attribute [local instance] Clarity.holds

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {ok : Inputs P} {D : Subtype P} {s : LivePlan ok D}
    {h d R : ℕ} {T : FlagData K h} {t : FrameData T d R}
    {Y : Panel 2 D.1 (PeriodFlags.Ix h d R)}

set_option maxHeartbeats 400000 in
/-- Remove a single closed set from the desk, independent of the
specialized point and of the index of the flag. -/
theorem CentralPlan.jet_open (p : CentralPlan ok D Y (flag T d R) s)
    (charts : ∀ u ∈ s.plan.inputs, u.seed.OnChart) (c : JetChart t D.1) :
    ∃ a : D.1.A, a ≠ 0 ∧ ∀ {L : Type} [Field L] (φ : D.1.A →+* L),
      φ a ≠ 0 → p.evaluate φ = c.target φ := by
  have : IsNoetherianRing D.1.A := Algebra.FiniteType.isNoetherianRing D.1.E D.1.A
  obtain ⟨hp, cp⟩ := p.columns charts
  obtain ⟨hc, cc⟩ := c.columns
  have same : p.family K D.1.val = c.family K D.1.val := by
    change (p.evaluate D.1.val).vecScale (algebraMap K K⸨X⸩) =
      (c.target D.1.val).vecScale (algebraMap K K⸨X⸩)
    rw [p.generic, c.generic]
  obtain ⟨a, ha, eq⟩ := hp.agree_on_open hc cp cc D.1.val D.1.inj same
  refine ⟨a, (map_ne_zero_iff _ D.1.inj).mp ha, ?_⟩
  intro L _ φ hφ
  apply ModuleFlag.scale_injective (algebraMap L L⸨X⸩)
  exact eq φ hφ

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
