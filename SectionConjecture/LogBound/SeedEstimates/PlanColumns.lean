import SectionConjecture.LogBound.SeedEstimates.CentralAtMark
import SectionConjecture.LogBound.SeedCategory.PlanColumns
import SectionConjecture.LogBound.SeedCategory.ConstantSpecialization

/-!
# Finite columns for the specialized central diagram

For #2720. After specializing each Laurent leaf, regard its flag as
constant in the formal variable. The same column tests then apply to
the central arrows, including preimages at points of smaller rank.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedCategory.Pivot

open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags
open scoped LaurentSeries

/-- Specialization and constant extension act on one step at a time. -/
theorem FiniteSteps.constant_sp {R n : Type} [CommRing R] {F : FlagFamily R n}
    (h : FiniteSteps F) :
    FiniteSteps (fun L _ φ => (F L φ).sp.vecScale (algebraMap L L⸨X⸩)) := by
  obtain ⟨T, hT, key, same⟩ := h
  refine ⟨T, hT, key, ?_⟩
  intro i j hij L _ φ
  simp only [ModuleFlag.vecScale, ModuleFlag.sp, ModuleFlag.integral, same i j hij φ]

end SectionConjecture.LogBound.SeedCategory.Pivot

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Transport SeedCategory.Pivot
open scoped LaurentSeries

attribute [local instance] Clarity.holds

namespace CentralPlan

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {ok : Inputs P} {D : Subtype P} {I : Type} [DecidableEq I] [Fintype I]
    {X : Panel 2 D.1 I} {F : ModuleFlag K I} {s : LivePlan ok D}

/-- The evaluated central diagram as a constant Laurent flag. -/
def family (p : CentralPlan ok D X F s) : FlagFamily D.1.A I :=
  fun L _ φ => (p.evaluate φ).vecScale (algebraMap L L⸨X⸩)

set_option maxHeartbeats 400000 in
/-- The charts of the actual Laurent inputs give finite column tests for
the central flag, uniformly over all points of the desk. -/
theorem columns (p : CentralPlan ok D X F s)
    (h : ∀ u ∈ s.plan.inputs, u.seed.OnChart) :
    FiniteSteps p.family ∧ ∀ j, HasColumns p.family j := by
  have : IsNoetherianRing D.1.A := Algebra.FiniteType.isNoetherianRing D.1.E D.1.A
  induction p with
  | sp _ t _ _ _ =>
    obtain ⟨steps, cols⟩ := t.columns h
    exact ⟨steps.constant_sp, fun j => (cols j).constant_sp⟩
  | @plus _ _ _ _ _ _ _ _ _ _ s t l r hl hr =>
    change ∀ u ∈ s.plan.inputs ++ t.plan.inputs, u.seed.OnChart at h
    obtain ⟨a, ca⟩ := hl (fun u hu => h u (List.mem_append_left _ hu))
    obtain ⟨b, cb⟩ := hr (fun u hu => h u (List.mem_append_right _ hu))
    have e : (l.plus r).family = fun (L : Type) (hL : Field L) (φ : D.1.A →+* L) => (l.family L φ).plus (r.family L φ) := by
      funext L _ φ
      exact ModuleFlag.scale_plus (algebraMap L L⸨X⸩) (l.evaluate φ) (r.evaluate φ)
    rw [e]
    exact ⟨a.plus b, fun j => (ca j).plus (cb j)⟩
  | map f epi l ih =>
    obtain ⟨steps, cols⟩ := ih h
    have e : (CentralPlan.map f epi l).family =
        fun (L : Type) (hL : Field L) (φ : D.1.A →+* L) => (l.family L φ).map (castL (f.dR.map φ)) := by
      funext L _ φ
      exact ModuleFlag.scale_map (algebraMap L L⸨X⸩) (l.evaluate φ) (f.dR.map φ)
    rw [e]
    exact ⟨steps.map f.dR, fun j => (cols j).map f.dR⟩
  | comap f mono l ih =>
    obtain ⟨steps, cols⟩ := ih h
    have e : (CentralPlan.comap f mono l).family =
        fun (L : Type) (hL : Field L) (φ : D.1.A →+* L) => (l.family L φ).comap (castL (f.dR.map φ)) := by
      funext L _ φ
      exact ModuleFlag.scale_comap (algebraMap L L⸨X⸩) (l.evaluate φ) (f.dR.map φ)
    rw [e]
    exact ⟨steps.comap f.dR, fun j => (cols j).comap f.dR⟩

end CentralPlan
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
