import SectionConjecture.LogBound.LocalTaylor.Data

/-!
# Passive Taylor slots on the same label space

Section 18, the second step. When this step contributes
the identity on fresh modes, the list of group elements
in the expansion does not change.
-/

namespace SectionConjecture.LogBound.IntegralFrames

noncomputable section

open OAI.NumberTheory.Transcendence PadicSchanuel
open LocalWeights LocalWeights.UltrametricAbsoluteValue
open LocalTaylor Matrix
open scoped Kronecker


variable {Γ L B J : Type} [Group Γ] [Fintype Γ] [DecidableEq L]
    [DecidableEq B] [UltrametricAbsoluteValue ℂ] {ρ : Γ →* Equiv.Perm L}

/-- Add the identity on a fresh set of modes, keeping the
order of the labels. -/
def retain (B : Type) [DecidableEq B] (A : Matrix (L × J) (L × J) ℂ) :
    Matrix (L × B × J) (L × B × J) ℂ :=
  Matrix.of fun x y =>
    (1 : Matrix B B ℂ) x.2.1 y.2.1 * A (x.1, x.2.2) (y.1, y.2.2)

/-- Every mode coefficient keeps its integral norm bound. -/
theorem retained {A : Matrix (L × J) (L × J) ℂ} (h : Collected ρ A) :
    Collected ρ (retain B A) := by
  obtain ⟨F, rfl, hF⟩ := h
  refine ⟨fun g => (1 : Matrix B B ℂ) ⊗ₖ F g, ?_, fun g => (hF g).one_kronecker⟩
  ext x y
  simp only [retain, Matrix.of_apply, Matrix.sum_apply, Finset.mul_sum, kroneckerMap_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

end
end SectionConjecture.LogBound.IntegralFrames
