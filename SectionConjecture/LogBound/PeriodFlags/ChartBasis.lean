import SectionConjecture.LogBound.PeriodFlags.RelativeFlag
import OAI.NumberTheory.Transcendence.Shared.FieldDerivation

/-!
# The coordinates of a period flag form a transcendence basis

The dual derivations prescribe arbitrary increments of the coordinates.
Their spanning property rules out any further independent coordinate.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PeriodFlags

open OAI.NumberTheory.Transcendence.FieldDerivation

variable {K : Type} [Field K] [CharZero K] {h : ℕ}

/-- The two derivation identities in the flag data characterize a full
system of independent coordinates, including in dimension zero. -/
theorem FlagData.isTranscendenceBasis (S : FlagData K h) :
    IsTranscendenceBasis ℚ S.y := by
  classical
  constructor
  · apply algebraicIndependent_iff_deriv.mpr
    intro v
    refine ⟨∑ j, v j • S.δ j, fun i => ?_⟩
    simp [S.δ_y]
  · intro s hs hsub
    refine Set.Subset.antisymm hsub ?_
    have hind : AlgebraicIndependent ℚ ((↑) : s → K) := hs
    obtain ⟨D, hD⟩ := derivation_of_independent hind
      (fun z => if z.val ∈ Set.range S.y then 0 else 1)
    have hz (j : Fin h) : D (S.y j) = 0 :=
      (hD ⟨S.y j, hsub ⟨j, rfl⟩⟩).trans (if_pos ⟨j, rfl⟩)
    have hzero : D = 0 := by
      rw [S.span D]
      simp [hz]
    intro a ha
    by_contra ha'
    have hone : D a = 1 := (hD ⟨a, ha⟩).trans (if_neg ha')
    rw [hzero, Derivation.zero_apply] at hone
    exact zero_ne_one hone

end SectionConjecture.LogBound.PeriodFlags
