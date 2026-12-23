import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.NumberTheory.Padics.Complex
import SectionConjecture.LogBound.UnitGrid.Disk

/-!
# Integral recovery on a grid of unit disks

Lemma 23.3 (`lem:mass`), the interpolation argument for
(23.5). All the hub rows will use the same ordinary unit grid.
A different radius and order may be used for each row.
-/

open Filter Topology MvPolynomial

namespace SectionConjecture.LogBound.UnitGrid

noncomputable section

variable {p b L : ℕ} [Fact p.Prime]

/-- A product grid with distinct residues on each axis. -/
structure Grid (p b L : ℕ) [Fact p.Prime] where
  axes : Fin b → Fin L → ℂ_[p]
  unit : ∀ i j, ‖axes i j‖ = 1
  apart : ∀ i j k, j ≠ k → ‖axes i j - axes i k‖ = 1
  dimension : 0 < b
  size : 0 < L

/-- A point of the product grid. -/
abbrev Cell (b L : ℕ) := Fin b → Fin L

/-- Two interpolations, each with at most one term per monomial
in the degree box. -/
def terms (b D : ℕ) := (D + 1) ^ b * (D + 1) ^ b

/-- Lemma 23.3
(`lem:mass`), the argument for (23.6) (`eq:hermiterec`), with constant
order m on s and zero elsewhere. The coefficient of each evaluation
is bounded by the inverse m-th power of the radius. The same
coefficients must work for every polynomial of degree at most D.

First recover the coefficients from Taylor data over the valuation
ring using the multiplicity bound on the residue grid and a unit
minor. For each selected Taylor coefficient interpolate on the
translated, rescaled unit torus. The two steps together use at
most `terms b D` evaluations. -/
theorem Grid.interpolate (g : Grid p b L) (s : Finset (Cell b L)) (m D : ℕ)
    (hs : D * L ^ (b - 1) < s.card * m)
    (x : Fin b → ℂ_[p]) (hx : ∀ i, ‖x i‖ = 1)
    (ρ : ℂ_[p]) (hρ : 0 < ‖ρ‖) (hρ' : ‖ρ‖ < 1) :
    ∃ (n : ℕ) (z : Fin n → Cell b L) (y : Fin n → Fin b → ℂ_[p]) (c : Fin n → ℂ_[p]),
      n ≤ terms b D ∧ (∀ j, z j ∈ s) ∧
      (∀ j i, ‖y j i - g.axes i (z j i)‖ = ‖ρ‖) ∧
      (∀ j, ‖c j‖ * ‖ρ‖ ^ m ≤ 1) ∧
      ∀ F : MvPolynomial (Fin b) ℂ_[p], F.totalDegree ≤ D →
        eval x F = ∑ j, c j * eval (y j) F := by
  obtain ⟨z, a, c, hz, ha, hc, h⟩ := integral g.axes (fun i j => (g.unit i j).le)
    g.apart s m D g.dimension g.size hs x (fun i => (hx i).le) 0
  choose y u hy hu hv using fun j => disk_coeff g.dimension D
    (fun i => g.axes i (z j i)) (a j) hρ
  let e := (Fintype.equivFin (Power b D × Power b D)).symm
  refine ⟨_, fun l => z (e l).1, fun l => y (e l).1 (e l).2,
    fun l => c (e l).1 * u (e l).1 (e l).2, ?_, fun l => hz _, fun l => hy _ _, ?_, ?_⟩
  · rw [Fintype.card_prod]
    exact Nat.mul_le_mul (Power.card_le _ _) (Power.card_le _ _)
  · intro l
    rw [norm_mul, mul_assoc]
    refine (mul_le_mul_of_nonneg_right (hc _) (by positivity)).trans ?_
    rw [one_mul]
    exact (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hρ.le hρ'.le (ha (e l).1).le)
      (norm_nonneg _)).trans (hu _ _)
  · intro F hF
    let f (t : Power b D × Power b D) := c t.1 * u t.1 t.2 * eval (y t.1 t.2) F
    change eval x F = ∑ l, f (e l)
    rw [Equiv.sum_comp, Fintype.sum_prod_type, ← shift_coeff_zero, h F hF]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hv j F hF, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => (mul_assoc _ _ _).symm

end
end SectionConjecture.LogBound.UnitGrid
