import SectionConjecture.LogBound.MixedCoefficients.Estimate

/-!
# The original radius at a single puncture

Theorem C.2 (`thm:many`) in the coordinates of Proposition C.3
(`prop:height`). A growing root order changes the exponent mesh.
The slope is measured against the radius of the original variable.
-/

namespace SectionConjecture.LogBound.MixedCoefficients

noncomputable section

open OAI.NumberTheory.Transcendence
open Schanuel.Places PadicSchanuel
open scoped Classical

variable {m : ℕ}

/-- Give the first coordinate, the root, weight 1. Ordinary coordinates
have the full root order as their weight. -/
def weights (m e : ℕ) : Fin (m + 1) → ℕ :=
  Fin.cons 1 (fun _ => e)

/-- All poles are in the first coordinate. -/
def pole (m j₀ : ℕ) : Fin (m + 1) → ℕ :=
  Fin.cons j₀ (fun _ => 0)

/-- Convert the integer line degree back to the fractional exponent
of the original coordinate. -/
theorem radius {e : ℕ} (he : 0 < e) {r : ℝ} (hr : 0 < r)
    (j₀ : ℕ) (a : ℕ) (I : Fin m → ℕ) :
    r ^ ((degree (weights m e) (Fin.cons a I) : ℤ) -
        degree (weights m e) (pole m j₀)) =
      (r ^ e) ^ (((∑ i, I i : ℕ) : ℝ) + ((a : ℝ) - j₀) / e) := by
  have he' : (e : ℝ) ≠ 0 := by positivity
  rw [← Real.rpow_natCast_mul hr.le, ← Real.rpow_intCast]
  congr 1
  simp only [degree, weights, pole, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    one_mul, mul_zero, Finset.sum_const_zero, add_zero, ← Finset.mul_sum]
  push_cast
  field_simp
  ring

/-- Equation `eq:rbound` with one punctured coordinate. The line
estimate has radius r in the root and R = r^e on the original base. -/
theorem cusp {e j₀ : ℕ} (he : 0 < e)
    {c : (Fin (m + 1) → ℕ) → ℂ} {v : FinitePlace} {r B : ℝ}
    (h : LineBound (weights m e) (pole m j₀) c v r B)
    (hr : 0 < r) (hB : 0 ≤ B) (j : ℤ) (hj : -(j₀ : ℤ) ≤ j) (I : Fin m → ℕ) :
    v.abv (c (Fin.cons (j + j₀).toNat I)) *
        (r ^ e) ^ (((∑ i, I i : ℕ) : ℝ) + (j : ℝ) / e) ≤ B := by
  have hw : ∀ i, 0 < weights m e i := by
    intro i
    cases i using Fin.cases <;> simp [weights, he]
  have H := h.mixed hw hr hB (Fin.cons (j + j₀).toNat I)
  have hj' : ((j + j₀).toNat : ℝ) - j₀ = (j : ℝ) := by
    exact_mod_cast (show ((j + j₀).toNat : ℤ) - (j₀ : ℤ) = j by omega)
  rwa [radius he hr, hj'] at H

end
end SectionConjecture.LogBound.MixedCoefficients
