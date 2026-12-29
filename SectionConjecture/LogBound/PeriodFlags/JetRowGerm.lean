import SectionConjecture.LogBound.PeriodFlags.GenericFrame

/-!
# Reading the relative flag on a horizontal section

After mapping the coefficients to a differential algebra, pairing the
covariant rows with a horizontal column gives the ordinary derivatives of
the relative equations. The letters of a word act in their given order.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PeriodFlags

noncomputable section

open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags
open Matrix

variable {K : Type} [Field K] [CharZero K] {h d R : ℕ}
    {B : Type} [CommRing B] [Algebra ℚ B]
    (S : FlagData K h) (σ : K →+* B)

/-- The dual connection satisfies the pairing rule after a differential
change of coefficients. The column may have arbitrary entries in `B`. -/
theorem deriv_pairing_map (D : Derivation ℚ K K) (D' : Derivation ℚ B B)
    (hD : ∀ x, D' (σ x) = σ (D x)) (r : Ix h d R → K) (v : Ix h d R → B) :
    D' ((σ ∘ r) ⬝ᵥ v) =
      (σ ∘ rowCov S d R D r) ⬝ᵥ v +
      (σ ∘ r) ⬝ᵥ (D' ∘ v + (conn S d R D).map σ *ᵥ v) := by
  have hr : σ ∘ rowCov S d R D r =
      D' ∘ (σ ∘ r) - ((σ ∘ r) ᵥ* (conn S d R D).map σ) := by
    funext i
    change σ (D (r i) - ((conn S d R D)ᵀ *ᵥ r) i) =
      D' (σ (r i)) - ((σ ∘ r) ᵥ* (conn S d R D).map σ) i
    rw [map_sub, hD, mulVec_transpose, RingHom.map_vecMul]
  have hd : D' ((σ ∘ r) ⬝ᵥ v) =
      (D' ∘ (σ ∘ r)) ⬝ᵥ v + (σ ∘ r) ⬝ᵥ (D' ∘ v) := by
    simp only [dotProduct, map_sum, Derivation.leibniz, smul_eq_mul, Function.comp_apply,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hd, hr, sub_dotProduct, dotProduct_add, dotProduct_mulVec]
  abel

variable (Δ : Fin h → Derivation ℚ B B) (hΔ : ∀ j x, Δ j (σ x) = σ (S.δ j x))
    (v : Ix h d R → B)
    (hv : ∀ j, Δ j ∘ v + (conn S d R (S.δ j)).map σ *ᵥ v = 0)

include hΔ hv

/-- Pairing with a horizontal column intertwines covariant differentiation
on arbitrary rows and ordinary differentiation on scalars, word by word. -/
theorem word_pairing_of_horizontal (r : Ix h d R → K) (w : List (Fin h)) :
    (σ ∘ word (rowCovAt S d R) w r) ⬝ᵥ v =
      word (fun j => (Δ j).toLinearMap) w ((σ ∘ r) ⬝ᵥ v) := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    simp only [word_cons, LinearMap.comp_apply, ← ih]
    have heq := deriv_pairing_map S σ (S.δ j) (Δ j) (hΔ j) (word (rowCovAt S d R) w r) v
    rw [hv j, dotProduct_zero, add_zero] at heq
    exact heq.symm

/-- The entry of the flag matrix applied to a horizontal column is the
indicated derivative of the corresponding relative equation. -/
theorem rows_mulVec_of_horizontal {n : ℕ} (μ : Request h d) (w : Word h n) :
    ((rows S d R n).map σ *ᵥ v) (μ, w) =
      word (fun j => (Δ j).toLinearMap) (List.ofFn w.2) ((σ ∘ row d R μ) ⬝ᵥ v) :=
  word_pairing_of_horizontal S σ Δ hΔ v hv (row d R μ) (List.ofFn w.2)

end
end SectionConjecture.LogBound.PeriodFlags
