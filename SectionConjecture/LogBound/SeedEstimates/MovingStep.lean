import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.Flags
import SectionConjecture.LogBound.SeedEstimates.CentralRead

/-!
# Reading a complex flag step in moving coordinates

For #2720. The test equations describe exactly the image of the moving
matrix. On this image the output has one common nonzero factor, which
can be cancelled on the target flag step before choosing the forgotten
coordinates. No scaling of the separate output columns is allowed.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.RationalRead

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems FormalFlags Matrix
open FlagInterpolation (push)

variable {I J W K : Type} [Fintype I] [Fintype J] [Fintype W] [Fintype K]
    (a : RationalRead W I) (C : Matrix W J ℚ) (B : Matrix J (K ⊕ I) ℂ)
    (μ : ℂ) (hμ : μ ≠ 0)
    (test : ∀ x, (a.test * C).map (algebraMap ℚ ℂ) *ᵥ x = 0 ↔ ∃ u, B *ᵥ u = x)
    (read : ∀ u, (a.out * C).map (algebraMap ℚ ℂ) *ᵥ (B *ᵥ u) = fun i => μ * u (.inr i))

include hμ test read

/-- The elimination is valid at every step, for both flag tapes. -/
theorem moving_step {A : ModuleFlag ℂ J} {T : ModuleFlag ℂ I}
    (carry : a.Carries (push (C.map (algebraMap ℚ ℂ)) A) T) (r : ℤ) (y : I → ℂ) :
    (∃ z, B *ᵥ Sum.elim z y ∈ A r) ↔ y ∈ T r := by
  have step (u : K ⊕ I → ℂ) :
      a.out.map (algebraMap ℚ ℂ) *ᵥ (C.map (algebraMap ℚ ℂ) *ᵥ (B *ᵥ u)) =
        fun i => μ * u (.inr i) := by
    rw [mulVec_mulVec, ← Matrix.map_mul, read]
  rw [← (T r).smul_mem_iff hμ, carry]
  constructor
  · rintro ⟨z, hz⟩
    let u := Sum.elim z y
    refine ⟨C.map (algebraMap ℚ ℂ) *ᵥ (B *ᵥ u), ⟨_, hz, rfl⟩, ?_, step u⟩
    rw [mulVec_mulVec, ← Matrix.map_mul]
    exact (test _).mpr ⟨u, rfl⟩
  · rintro ⟨x, ⟨v, hv, rfl⟩, h, out⟩
    change a.test.map (algebraMap ℚ ℂ) *ᵥ (C.map (algebraMap ℚ ℂ) *ᵥ v) = 0 at h
    rw [mulVec_mulVec, ← Matrix.map_mul] at h
    obtain ⟨u, rfl⟩ := (test _).mp h
    have coord (i : I) : u (.inr i) = y i :=
      mul_left_cancel₀ hμ (congrFun ((step u).symm.trans out) i)
    have eq : Sum.elim (fun k => u (.inl k)) y = u := by
      funext i
      cases i with
      | inl k => rfl
      | inr j => exact (coord j).symm
    exact ⟨fun k => u (.inl k), by rw [eq]; exact hv⟩

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.RationalRead
