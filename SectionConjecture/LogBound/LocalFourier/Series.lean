import SectionConjecture.LogBound.LocalFourier.Algebra
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Reading the coefficient matrices of a formal frame

Pass from the formal frame of [S] to the Taylor coefficients used in
Lemma 21.5 (`lem:fixD`). Multiplication gives the convolution in the
order of the two matrix factors.
-/

namespace SectionConjecture.LogBound.LocalFourier

noncomputable section

open OAI.NumberTheory.Transcendence
open PadicSchanuel.LocalWeights PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open OAI.Analysis
open LocalTaylor PowerSeries

variable {L Γ : Type}

/-- A single Taylor coefficient in each matrix entry. -/
def atDegree (n : ℕ) : Matrix L L ℂ⟦X⟧ →+ Matrix L L ℂ where
  toFun F := F.map (coeff n)
  map_zero' := by ext i j; simp
  map_add' F G := by ext i j; simp

/-- Multiplying a fixed projector by a scalar series. -/
theorem atDegree_smul (n : ℕ) (u : ℂ⟦X⟧) (A : Matrix L L ℂ) :
    atDegree n (u • A.map (algebraMap ℂ ℂ⟦X⟧)) = coeff n u • A := by
  ext i j
  exact coeff_mul_C n u (A i j)

variable [Fintype L]

/-- Coefficient of the product in the range convention of
`LocalTaylor.InverseTo`. -/
theorem atDegree_mul (F G : Matrix L L ℂ⟦X⟧) (n : ℕ) :
    atDegree n (F * G) =
      ∑ i ∈ Finset.range (n + 1), atDegree i F * atDegree (n - i) G := by
  ext a b
  simp only [atDegree, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Matrix.map_apply, Matrix.mul_apply,
    map_sum, coeff_mul, Matrix.sum_apply]
  rw [Finset.sum_comm]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => ∑ k, coeff i (F a k) * coeff j (G k b)) n

variable [DecidableEq L]

/-- The full inverse identity implies every truncated identity. -/
theorem inverse {F G : Matrix L L ℂ⟦X⟧} (h : F * G = 1) (n : ℕ) :
    InverseTo n (fun i => atDegree i F) (fun i => atDegree i G) := by
  intro i _
  rw [← atDegree_mul, h]
  ext a b
  by_cases hi : i = 0 <;> by_cases hab : a = b <;>
    simp [atDegree, Matrix.one_apply, coeff_one, hi, hab]

variable [Group Γ] [Fintype Γ] [UltrametricAbsoluteValue ℂ]
  {ρ : Γ →* Equiv.Perm L}

/-- Closure under multiplication before truncation. -/
theorem product {F G : Matrix L L ℂ⟦X⟧}
    (hF : ∀ i, Coefficient ρ (atDegree i F)) (hG : ∀ i, Coefficient ρ (atDegree i G))
    (i : ℕ) : Coefficient ρ (atDegree i (F * G)) := by
  rw [atDegree_mul]
  exact sum _ fun _ _ => mul (hF _) (hG _)

end
end SectionConjecture.LogBound.LocalFourier
