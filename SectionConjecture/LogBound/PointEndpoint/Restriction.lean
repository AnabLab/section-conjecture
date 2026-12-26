import SectionConjecture.LogBound.PointEndpoint.Relative

/-!
# Returning a chart series to the issued field

Trperiod 981–1009. Compute with the full endpoint in the algebraic
closure. Descend the normalized displacement into the field carrying
both the data of the chart and the initial root.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PointEndpoint

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds Real
open PointRoots MovingGates LocalSplitting
open scoped Classical

variable {J K : Type} [Field K] (φ : K →+* qbar) {x : Puiseux J qbar}

theorem relative_up (f : Puiseux J K) :
    relative (up φ f) =
      up φ (HahnSeries.C (f.coeff 0)⁻¹ * (f - HahnSeries.C (f.coeff 0))) := by
  rw [relative, delta, map_mul, map_sub, up_C, up_C, coeff_up, map_inv₀ φ]

theorem recover (h : x ∈ Set.range (up φ)) :
    up φ (down φ (relative x)) = relative x := by
  apply up_down
  obtain ⟨f, rfl⟩ := h
  exact ⟨_, (relative_up φ f).symm⟩

variable [Fintype J] {e : J → ℕ+} {g : J → ℝ}
    {v : Option Nat.Primes} (σ : qbar →+* completedAt v) {c : ℝ}

omit [Fintype J] in
theorem based_down (h : x ∈ Set.range (up φ)) (hn : ∀ i ∈ x.support, 0 ≤ i) :
    Based (down φ (relative x)) := by
  intro i hi
  apply based x hn
  rwa [← recover φ h, support_up]

theorem bill_down (h : x ∈ Set.range (up φ)) (hb : Bill e v σ g 0 c (relative x)) :
    Bill e v (σ.comp φ) g 0 c (down φ (relative x)) := by
  apply CompositeHeights.descent φ σ (fun _ => rfl)
  change Bill e v σ g 0 c (up φ (down φ (relative x)))
  rwa [recover φ h]

variable {I : Type} [Fintype I] [DecidableEq I] [DecidableEq J]

theorem run_mem (s : Subst I J qbar) (f : Puiseux I qbar)
    (hf : ∀ a, f.coeff a ∈ Set.range φ)
    (hs : ∀ j ∈ s.moved, ∀ a, (s.U j).coeff a ∈ Set.range φ) :
    s.run f ∈ Set.range (up φ) :=
  (mem_range_up_iff _ _).mpr (s.coeff_run_mem φ.range hf hs)

end
end SectionConjecture.LogBound.PointEndpoint
