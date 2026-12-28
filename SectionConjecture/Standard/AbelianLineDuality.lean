import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.EulerBasic
import OAI.AlgebraicGeometry.FunctionFieldBSD.IntersectionTheory.Basic
import OAI.NumberTheory.Transcendence.MixedTate.AV.Lie
import OAI.NumberTheory.Transcendence.MixedTate.AV.Motive

/-!
# Serre duality for line bundles on an abelian variety

Reversing the cohomological degrees in the Euler sum gives the sign
`(-1) ^ A.dim` in the polarization degree formula.
-/

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace SectionConjecture.Standard.Rosati

variable {k : Type} [Field k] {A : AGp (Sp k)}

/-- **Standard result.** Numerical Serre duality for any line bundle on an abelian
variety. See the Stacks Project, §48.27, Lemma 48.27.5 and Remark 48.27.6.
For the non-degenerate case compare van der Geer–Moonen, *Abelian Varieties*,
Chapter IX, proof of Theorem (9.11), equation (12). The resulting Euler sign enters
the polarization degree formula used for Rosati positivity in §2, `lemma:real-calculus`,
of *The Abelian Zilber–Pink Conjecture* (24 September 2026).

Smoothness identifies the dimension with the rank of the Lie algebra. Translation
extends a volume form at the identity to a trivialization of the canonical bundle.
Serre duality on the smooth proper variety then pairs the indicated cohomology
groups perfectly. Properness gives finite dimensionality. Outside `[0, A.dim]`,
one degree is negative and the other exceeds the dimension, so both groups vanish.

Searched Mathlib, TauCeti, openai/math, Stacks and this project. TauCeti's
`AlgebraicGeometry.LineBundle.SerreDuality` treats curves. In openai/math,
`PadicHodge.IntegralComparison.Smooth.ProjectiveSerre` treats the structure
sheaf of a smooth projective subscheme in a different cohomology model from
`ModSh.h`. This needs further decomposition. -/
theorem h_inv_of_abVar (hA : A.AbVar) (L : A.alg.X.Line) (i : ℤ) :
    (L⁻¹).toMod.h A.alg.π i = L.toMod.h A.alg.π ((A.dim : ℤ) - i) := by
  sorry

/-- The Euler characteristic of the inverse line bundle acquires the sign
`(-1) ^ A.dim` in the product calculation of van der Geer–Moonen, *Abelian Varieties*,
Chapter IX, proof of Theorem (9.11). -/
theorem euler_inv_of_abVar (hA : A.AbVar) (L : A.alg.X.Line) :
    (L⁻¹).euler A.alg.π = (-1 : ℤ) ^ A.dim * L.euler A.alg.π := by
  have hvanish (M : A.alg.X.Line) (i : ℕ) (hi : A.dim + 1 ≤ i) :
      M.toMod.h A.alg.π i = 0 := by
    rw [← inv_inv M, h_inv_of_abVar hA]
    exact (M⁻¹).toMod.h_neg _ (by omega)
  unfold LineBundle.euler
  rw [ModSh.euler_eq_sum_of_vanish _ _ (hvanish L⁻¹),
    ModSh.euler_eq_sum_of_vanish _ _ (hvanish L), ← Finset.sum_range_reflect, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hle : i ≤ A.dim := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hsign : (-1 : ℤ) ^ (A.dim - i) = (-1) ^ A.dim * (-1) ^ i := by
    rw [← pow_add, show A.dim + i = A.dim - i + 2 * i by omega,
      pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
  rw [Nat.add_sub_cancel, h_inv_of_abVar hA, Nat.cast_sub hle, sub_sub_cancel, hsign, mul_assoc]

end SectionConjecture.Standard.Rosati
