import SectionConjecture.LogBound.SeedCategory.LeafColumns

/-!
# Operations on the flags at an input of a Laurent construction

For #2721, #3672. The operations are the unit, tensor and dual of
Availability.GenerationRules. A single framed family on a chart stays
framed under these operations. The frame precedes the choice of fields.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedCategory.Pivot

open Matrix
open scoped LaurentSeries PowerSeries Kronecker
open OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems.FormalFlags
open OAI.AlgebraicGeometry.ZilberPink.FlagGeneration

variable {R m n : Type} [CommRing R] [Fintype n] [DecidableEq n]
  [Fintype m] [DecidableEq m]

/-- A single invertible frame and a labelling that work over the whole chart. -/
def OrdinaryFuel (F : FlagFamily R n) : Prop :=
  ∃ (A : GL n R⟦X⟧) (e : n → ℤ), ∀ {K : Type} [Field K] (ψ : R →+* K),
    F K ψ = framed (spec ψ A.val) e

theorem OrdinaryFuel.unit (R : Type) [CommRing R] :
    OrdinaryFuel (R := R) (n := Unit) (fun _ _ _ => ModuleFlag.jump 0) := by
  refine ⟨1, fun _ => 0, fun {K} _ ψ => ?_⟩
  let σ : R⟦X⟧ →+* K⸨X⸩ := (algebraMap K⟦X⟧ K⸨X⸩).comp (PowerSeries.map ψ)
  change ModuleFlag.jump 0 = framed (GeneralLinearGroup.map σ 1).val _
  rw [map_one, Units.val_one]
  exact jump_framed 0

theorem OrdinaryFuel.dual {F : FlagFamily R n} (h : OrdinaryFuel F) :
    OrdinaryFuel (fun K _ ψ => dualF (F K ψ)) := by
  obtain ⟨A, e, hA⟩ := h
  refine ⟨glDual A, -e, fun {K} _ ψ => ?_⟩
  let σ : R⟦X⟧ →+* K⸨X⸩ := (algebraMap K⟦X⟧ K⸨X⸩).comp (PowerSeries.map ψ)
  have h1 := dual_framed (GeneralLinearGroup.map σ A) e
  rw [← map_glDual] at h1
  change dualF (F K ψ) = framed (GeneralLinearGroup.map σ (glDual A)).val (-e)
  rw [hA ψ]
  exact h1

theorem OrdinaryFuel.tensor {F : FlagFamily R n} {G : FlagFamily R m}
    (h : OrdinaryFuel F) (g : OrdinaryFuel G) :
    OrdinaryFuel (fun K _ ψ => (F K ψ).tensor (G K ψ)) := by
  obtain ⟨A, e, hA⟩ := h
  obtain ⟨B, d, hB⟩ := g
  refine ⟨glTens (A, B), fun r => e r.1 + d r.2, fun {K} _ ψ => ?_⟩
  let σ : R⟦X⟧ →+* K⸨X⸩ := (algebraMap K⟦X⟧ K⸨X⸩).comp (PowerSeries.map ψ)
  have h1 := tensor_framed (GeneralLinearGroup.map σ A) (GeneralLinearGroup.map σ B) e d
  rw [← map_glTens] at h1
  change (F K ψ).tensor (G K ψ) = framed (GeneralLinearGroup.map σ (glTens (A, B))).val _
  rw [hA ψ, hB ψ]
  exact h1

end SectionConjecture.LogBound.SeedCategory.Pivot
