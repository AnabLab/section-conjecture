import Mathlib.FieldTheory.Separable
import Mathlib.Algebra.MvPolynomial.Degrees
import SectionConjecture.LogBound.GeneratingLine.Formula

/-! Pull back the equation of the reduced complement to the varying line. -/

set_option autoImplicit false

noncomputable section
open scoped unitInterval
open Polynomial

namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine

variable {E : Type} [Field E] [Algebra E ℂ] {ι : Type} [Fintype ι]

variable {c v : ι → E}

/-- A change of the numerator which preserves the auxiliary value and first jet. -/
def Formula.perturb (P : Formula c v) (m : ℕ) (a : ι → E) : Formula c v where
  D := P.D
  B := P.B
  A i := P.A i + (X - 1) * X^m * C (a i)
  at_zero := P.at_zero
  at_one := P.at_one
  cancel := P.cancel
  aux i := by simp [P.aux]

/-- D times the i-th coordinate with input b. -/
def Formula.num (P : Formula c v) (b : ι → ℂ) (i : ι) : ℂ[X] :=
  (C (b i) + X * C (algebraMap E ℂ (v i))) * P.D.map (algebraMap E ℂ) +
    X^2 * ((P.A i).map (algebraMap E ℂ) + P.B.map (algebraMap E ℂ) * C (b i))

/-- Homogenized pullback of the reduced complement of the product open.
The denominator is treated separately, with its fixed roots as extra punctures. -/
def Formula.cleared (P : Formula c v) (g : MvPolynomial ι ℂ) (b : ι → ℂ) : ℂ[X] :=
  ∑ d ∈ g.support, C (g.coeff d) *
    P.D.map (algebraMap E ℂ) ^ (g.totalDegree - d.sum (fun _ e => e)) *
    ∏ i, P.num b i ^ d i

/-- After removing the two prescribed zeros, all remaining roots are
simple at the reference point, disjoint from the poles and from 0 and 1.
The degree cannot jump on varying the horizontal input. -/
def GoodHoles (P : Formula c v) (g : MvPolynomial ι ℂ) (x : ι → ℂ) : Prop :=
  ∃ Q : ℂ[X], P.cleared g x = X^2 * Q ∧ Q.Separable ∧
    Q.eval 0 ≠ 0 ∧ Q.eval 1 ≠ 0 ∧ IsCoprime Q (P.D.map (algebraMap E ℂ)) ∧
    0 < Q.natDegree ∧ ∀ b, (P.cleared g b).natDegree = Q.natDegree + 2

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine
