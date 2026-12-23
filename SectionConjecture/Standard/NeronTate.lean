import SectionConjecture.AbelianVarieties.Points
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Defs
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.NumberTheory.Padics.Complex

/-!
# Néron–Tate heights and Masser's lower bound

Let `F ⊆ ℂ_[p]` be a number field and `A` an abelian variety over `F`. The
Néron–Tate height `ĥ_L` of a symmetric ample line bundle `L` is a nonnegative
quadratic function on the algebraic points of `A`. It is bounded above by a
linear function of the Weil height of the coordinates in every affine chart.
Masser proved a lower bound for `ĥ_L` on nontorsion points that is polynomial
in the degree of a field of definition.

Only algebraic points matter: the values of the height elsewhere are arbitrary.
The Weil height is openai/math's `Arith.affineHeight`, the absolute logarithmic
height of the tuple `(1 : x₁ : … : xₙ)`.
-/

open SAV

namespace SectionConjecture.Standard

noncomputable section

variable {p : ℕ} [Fact p.Prime] {F : IntermediateField ℚ ℂ_[p]}

/-- Points of `A` defined over the algebraic closure of `F` in `ℂ_[p]`. -/
def AlgebraicPoint (A : AbVar F) (x : A.Point ℂ_[p]) : Prop :=
  ∃ y : A.Point (algebraicClosure F ℂ_[p]), A.map (algebraicClosure F ℂ_[p]).val y = x

/-- The properties of a Néron–Tate height used in Proposition 11.1: on algebraic
points it is a nonnegative function satisfying the parallelogram law, and in each
affine chart it is at most linear in the Weil height of the coordinates. -/
structure IsHeight (A : AbVar F) (h : A.Point ℂ_[p] → ℝ) : Prop where
  nonneg : ∀ x, AlgebraicPoint A x → 0 ≤ h x
  parallelogram : ∀ x y, AlgebraicPoint A x → AlgebraicPoint A y →
    h (x + y) + h (x - y) = 2 * h x + 2 * h y
  le_weil : ∀ (C : AV.Chart A) (s : Finset C.R), Algebra.adjoin F (s : Set C.R) = ⊤ →
    ∃ B : ℝ, ∀ g : C.R →ₐ[F] ℂ_[p], (∀ r, IsAlgebraic ℚ (g r)) →
      h (C.point g) ≤ B * (1 + OAI.NumberTheory.Transcendence.Arith.affineHeight
        fun r : s => g r)

/-- **Standard result.** Néron–Tate heights and Masser's lower bound.

Fix a symmetric ample line bundle `L` on `A` (for example `M ⊗ [-1]^*M` for `M`
very ample) and let `h = ĥ_L` on algebraic points, `0` elsewhere.

* Hindry–Silverman, *Diophantine Geometry*, Theorem B.5.1 and Proposition B.5.3:
  `ĥ_L` is a quadratic form on `A(ℚ̄)` (whence the parallelogram law), it is
  nonnegative, `ĥ_L = h_L + O(1)`, and `ĥ_L(P) = 0` exactly for torsion `P`.
* Hindry–Silverman, Theorem B.2.5(a) with B.3.2: a morphism to projective space,
  given on finitely many principal opens of an affine chart by polynomials in its
  coordinates, raises the Weil height at most linearly. This gives `le_weil`.
* Masser, *Small values of the quadratic part of the Néron–Tate height on an
  abelian variety*, Compositio Math. 53 (1984), 153–170, Main Theorem: there are
  `c > 0` and `κ` (depending on `A`, `F` and `L`) with `ĥ_L(P) ≥ c D^{-κ}` for every
  nontorsion `P` defined over an extension of `F` of degree `D`. See also David,
  *Minorations de hauteurs sur les variétés abéliennes*, Bull. SMF 121 (1993),
  and Gaudron's statement (`κ = 2g + 1 + ε`).

Searched for a Lean proof (issue #99): Mathlib has Weil heights of tuples over
number fields only; TauCeti (pinned) has the canonical height of elliptic curves
(`Point.canonicalHeight`); openai/math has Weil height machines
(`OAI.NumberTheory.Vojta.Geometry.heightSpec`) and Tate's limit construction in
`Transcendence/Exponential/Heights`, but no canonical height on an abelian variety
in our `SAV.AbVar` format and no lower bound of Masser type. -/
theorem exists_isHeight_masser [FiniteDimensional ℚ F] (A : AbVar F) :
    ∃ h : A.Point ℂ_[p] → ℝ, IsHeight A h ∧ ∃ c : ℝ, 0 < c ∧ ∃ κ : ℕ,
      ∀ (K : IntermediateField F ℂ_[p]) [FiniteDimensional F K] (y : A.Point K),
        ¬IsOfFinAddOrder (A.map K.val y) →
          c ≤ (Module.finrank F K : ℝ) ^ κ * h (A.map K.val y) := by
  sorry

end

end SectionConjecture.Standard