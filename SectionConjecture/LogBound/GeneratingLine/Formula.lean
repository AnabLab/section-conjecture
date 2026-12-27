import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Path
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
Rational lines for the paired variation in #2721 and #3672.
In the application ι indexes the coordinates in the two affine boundary charts.
The vector c is the diagonal auxiliary point, v is one on each cusp coordinate
and zero elsewhere, and b is the moving point on the two faces.
-/

set_option autoImplicit false

noncomputable section
open scoped unitInterval
open Polynomial

namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine

variable {E : Type} [Field E] [Algebra E ℂ] {ι : Type} [Fintype ι]

/-- The same formula over the ground field at every horizontal input b.
The numerator of the correction is affine in b, and D is independent of b.
No tangent change at zero. At one both factors land at the auxiliary point. -/
structure Formula (c v : ι → E) where
  D : E[X]
  B : E[X]
  A : ι → E[X]
  at_zero : D.eval 0 ≠ 0
  at_one : D.eval 1 ≠ 0
  cancel : B.eval 1 = -D.eval 1
  aux : ∀ i, (A i).eval 1 = (c i - v i) * D.eval 1

variable {c v : ι → E}

def Formula.atPoint (P : Formula c v) (b : ι → ℂ) (w : ℂ) : ι → ℂ :=
  fun i => b i + w * algebraMap E ℂ (v i) +
    w^2 * (aeval w (P.A i) + aeval w P.B * b i) / aeval w P.D

/-- Uniform over a compact set of horizontal inputs. The loop on the right
is allowed pauses at the endpoints. Choose the tolerance below the distance
of the prescribed compact tracks from the complement of the product open.
The inequality then supplies a based straight homotopy on each loop.
The path in the w-line is fixed before the choice of b. -/
def Shadows {J : Type} (P : Formula c v) (K : Set (ι → ℂ))
    (γ : J → Path (algebraMap E ℂ ∘ c) (algebraMap E ℂ ∘ c)) (δ : ℝ) : Prop :=
  ∀ j, ∃ (w : Path (1 : ℂ) 1) (u : C(I, I)), u 0 = 0 ∧ u 1 = 1 ∧
    ∀ t, 1 ≤ ‖w t‖ ∧ aeval (w t) P.D ≠ 0 ∧
      ∀ b ∈ K, ‖P.atPoint b (w t) - γ j (u t)‖ < δ

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine
