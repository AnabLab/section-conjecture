import SectionConjecture.LogBound.PlaneAnchor.PeriodBlocks
import SectionConjecture.LogBound.PlaneAnchor.Subdivision
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Weighted finite parts under subdivision and reversal

For trperiod, Lemma `lem:gen`, C2.14–16 of #2721. Pack ordinary legs
and crossings in their original order. A detour through a fixed cut
and back cancels in the finite part.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open MeasureTheory MvPolynomial

variable {J : Type} [Fintype J]

/-- Evaluate a linear combination of the central numerators in the
order used by the dot product of a period row with the weights. -/
theorem weighted_columns (v : J → ℂ) {A : J → ℂ × ℂ → ℂ}
    {col : J → MvPolynomial (Fin 2) ℂ} {g : MvPolynomial (Fin 2) ℂ}
    (hcol : ∀ j (z : ℂ × ℂ), A j z = eval ![z.1, z.2] (col j))
    (eq : (∑ j, MvPolynomial.C (v j) * col j) = g) (z : ℂ × ℂ) :
    (∑ j, A j z * v j) = eval ![z.1, z.2] g := by
  rw [← eq, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hcol, map_mul, eval_C, mul_comm]

namespace PeriodBlock

variable {X Z : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {p : X} {w : X → ℂ} {q : Z} {n : ℕ}

/-- First sum the columns of each leg against the prescribed weights.
The reindexing used for the affine clock does not change the result. -/
theorem weighted_pack (D : Fin n → PeriodBlock J p w q) (v : J → ℂ) (z : Z) :
    (fun j => (pack D).total j z) ⬝ᵥ v = ∑ i, (fun j => (D i).total j z) ⬝ᵥ v := by
  simp only [dotProduct, total_pack, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- Sum the finite parts of mixed nodal and regular legs along the
original return. Only integrability on each oriented piece is needed. -/
theorem weighted_subdivision (D : Fin n → PeriodBlock J p w q) (v : J → ℂ)
    (a : Fin (n + 1) → ℝ) {h : ℝ → ℂ}
    (leg : ∀ i : Fin n, IntervalIntegrable h volume (a i.castSucc) (a i.succ) ∧
      (fun j => (D i).total j q) ⬝ᵥ v = ∫ t in a i.castSucc..a i.succ, h t) :
    IntervalIntegrable h volume (a 0) (a (Fin.last n)) ∧
      (fun j => (pack D).total j q) ⬝ᵥ v = ∫ t in a 0..a (Fin.last n), h t := by
  have hsum := PlaneTest.integral_contributions (f := h) a
    (fun i => (fun j => (D i).total j q) ⬝ᵥ v) (fun i => ⟨(leg i).1, (leg i).2.symm⟩)
  exact ⟨hsum.1, (weighted_pack D v q).trans hsum.2.symm⟩

/-- Reverse a crossing to enter through the second branch. -/
theorem weighted_reverse (D : PeriodBlock J p w q) (v₀ : J → ℂ) :
    (fun j => D.reverse.total j q) ⬝ᵥ v₀ = -((fun j => D.total j q) ⬝ᵥ v₀) := by
  simp only [dotProduct, total_reverse, neg_mul, Finset.sum_neg_distrib]

/-- Consecutive crossings through an auxiliary cut on the other branch
give the same endpoint formula for two cuts on a single branch. -/
theorem weighted_pair {D E : PeriodBlock J p w q} {v₀ : J → ℂ} {u v z : ℂ}
    (hD : (fun j => D.total j q) ⬝ᵥ v₀ = z - u)
    (hE : (fun j => E.total j q) ⬝ᵥ v₀ = z - v) :
    (fun j => (pack ![D, E.reverse]).total j q) ⬝ᵥ v₀ = v - u := by
  rw [weighted_pack, Fin.sum_univ_two]
  change (fun j => D.total j q) ⬝ᵥ v₀ + (fun j => E.reverse.total j q) ⬝ᵥ v₀ = _
  rw [weighted_reverse, hD, hE]
  abel

end PeriodBlock

end SectionConjecture.LogBound.PlaneAnchor
