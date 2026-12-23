import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.NumberTheory.Padics.Complex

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

/-- **Large, needs further decomposition.** Lemma 23.3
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
  sorry

end
end SectionConjecture.LogBound.UnitGrid
