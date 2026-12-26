import SectionConjecture.LogBound.FullRows.LeafSeries
import OAI.NumberTheory.Transcendence.VolumeComparison.ArithmeticTests.ValidEvaluation
import OAI.NumberTheory.Transcendence.VolumeComparison.Tint

/-!
# Convergence at the outer corner of a stored gate

Trmark 309–318 and trmean 217–250. The archimedean budget controls
both matrices at the slope itself. This gives an outer corner for
continuation to all samples taken at strictly greater depths.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux FullRows

variable {J K X : Type} [Field K] [NumberField K] [Fintype J] [Fintype X] [DecidableEq X]
  {e : J → ℕ+} {φ : K →+* qbar} {s : GrowthBudget K e} {G : Air J qbar X}

/-- Every choice of phases works at depths at least the stored slopes. -/
theorem absoluteGate_of_stored (hG : Stored φ s G) (τ : qbar →+* ℂ) {S : J → ℝ}
    (hS : ∀ j, s.h none (τ.comp φ) j ≤ S j) {z : J → ℂ}
    (hz : ∀ j, ‖z j‖ = rad e S j) : AbsoluteGate τ z G := by
  have hi : Inside e s.m S z := ⟨fun j => (hz j).le, fun j _ => hz j⟩
  obtain ⟨ha, hb⟩ := hG.carries
  rw [← hG.upU_downU]
  exact ⟨(absoluteM_up φ τ z (downU φ G).val).mpr
      ((ha.bulk none (τ.comp φ)).absolute_arch rfl ha.pole hi hS),
    (absoluteM_up φ τ z (downU φ G).inv).mpr
      ((hb.bulk none (τ.comp φ)).absolute_arch rfl hb.pole hi hS)⟩

/-- The actual sample of the gate at arbitrary angles. -/
theorem absoluteGate_tint_of_stored (hG : Stored φ s G) (τ : qbar →+* ℂ) {S : J → ℝ}
    (hS : ∀ j, s.h none (τ.comp φ) j ≤ S j) (θ : J → Circle) :
    AbsoluteGate τ (tint e S θ) G :=
  absoluteGate_of_stored hG τ hS (norm_tint e S θ)

/-- The positive real corner at the stored archimedean slopes. -/
theorem absoluteGate_price_corner (hG : Stored φ s G) (τ : qbar →+* ℂ) :
    AbsoluteGate τ (tint e (s.h none (τ.comp φ)) 1) G :=
  absoluteGate_tint_of_stored hG τ (fun _ => le_rfl) 1

end SectionConjecture.LogBound.TraceCharts
