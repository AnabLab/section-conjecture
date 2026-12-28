import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.EulerBasic
import OAI.AlgebraicGeometry.FunctionFieldBSD.IntersectionTheory.Basic

/-!
# Euler characteristic of an external product of line bundles

We allow any pullback square over a field. In the polarization degree formula
the isomorphism `(x, y) ↦ (x + y, x)` lets us use addition and the first projection
as the two maps from the square of an abelian variety.
-/

open CategoryTheory Limits AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace SectionConjecture.Standard.Rosati

variable {k : Type} [Field k] {X Y Z : Scheme.{0}}
  {f : X ⟶ Sp k} {g : Y ⟶ Sp k} [IsProper f] [IsProper g] {p : Z ⟶ X} {q : Z ⟶ Y}

/-- **Standard result.** Numerical Künneth formula for line bundles on proper schemes
over a field, Stacks Project, Lemma 33.29.1 (Tag 0BED). This gives the product calculation
in van der Geer–Moonen, *Abelian Varieties*, Chapter IX, proof of Theorem (9.11),
used for Rosati positivity in §2, `lemma:real-calculus`, of *The Abelian Zilber–Pink
Conjecture* (24 September 2026).

The pullback identifies `Z` with the product over `k`. By Künneth, the degree `n`
cohomology of the external product is the direct sum of `Hⁱ(X, L) ⊗ₖ Hʲ(Y, M)`
over `i + j = n`. Properness makes these spaces finite dimensional, so taking
dimensions gives the sum of products.

Searched Mathlib, TauCeti, openai/math, Stacks and this project. In openai/math,
`Scheme.OKunneth.qcqs` in `FunctionFieldBSD.InfinitesimalLifting.Kun` treats the
structure sheaf. `StacksFrontier.AlgebraicGeometry.Cohomology.CechKunneth.KunnethFormula`
uses a different sheaf cohomology model from `ModSh.h`. This needs further decomposition. -/
theorem h_external_product (hp : IsPullback p q f g) (L : X.Line) (M : Y.Line) (n : ℕ) :
    (p.lineMap L * q.lineMap M).toMod.h (p ≫ f) n =
      ∑ ij ∈ Finset.antidiagonal n, L.toMod.h f ij.1 * M.toMod.h g ij.2 := by
  sorry

/-- Multiplicativity of the Euler characteristic for the external product, as used
for `L` and its inverse in van der Geer–Moonen, *Abelian Varieties*, proof of (9.11). -/
theorem euler_external_product (hp : IsPullback p q f g) (L : X.Line) (M : Y.Line) :
    (p.picMap (X.pic L) + q.picMap (Y.pic M)).euler (p ≫ f) = L.euler f * M.euler g := by
  have := f.noetherian_dom
  have := g.noetherian_dom
  obtain ⟨d, hd⟩ := f.exists_krullDim_le
  obtain ⟨e, he⟩ := g.exists_krullDim_le
  let s := Finset.range (d + 1) ×ˢ Finset.range (e + 1)
  -- Restrict each antidiagonal to the rectangle where both factors can be nonzero.
  have hsum (n : ℕ) :
      (p.lineMap L * q.lineMap M).toMod.h (p ≫ f) n =
        ∑ ij ∈ s with ij.1 + ij.2 = n, L.toMod.h f ij.1 * M.toMod.h g ij.2 := by
    rw [h_external_product hp L M n]
    symm
    refine Finset.sum_subset (fun ij hij =>
      Finset.mem_antidiagonal.mpr (Finset.mem_filter.mp hij).2) ?_
    intro ij hij hout
    have hs : ij ∉ s := fun h =>
      hout (Finset.mem_filter.mpr ⟨h, Finset.mem_antidiagonal.mp hij⟩)
    simp only [s, Finset.mem_product, Finset.mem_range] at hs
    by_cases hi : d < ij.1
    · rw [L.toMod.h_vanish f hd (by omega), zero_mul]
    · rw [M.toMod.h_vanish g he (by omega), mul_zero]
  have hdeg : ∀ ij ∈ s, ij.1 + ij.2 ∈ Finset.range (d + e + 1) := by
    intro ij hij
    simp only [s, Finset.mem_product, Finset.mem_range] at hij ⊢
    omega
  have hvanish (n : ℕ) (hn : d + e + 1 ≤ n) :
      (p.lineMap L * q.lineMap M).toMod.h (p ≫ f) n = 0 := by
    rw [hsum n]
    refine Finset.sum_eq_zero fun ij hij => ?_
    obtain ⟨hs, rfl⟩ := Finset.mem_filter.mp hij
    exact (hn.not_gt (Finset.mem_range.mp (hdeg ij hs))).elim
  rw [p.picMap_pic, q.picMap_pic, ← Z.pic_mul, Scheme.Pic.euler_pic]
  unfold LineBundle.euler
  -- Group the product of the two alternating sums by total degree.
  rw [ModSh.euler_eq_sum_of_vanish _ _ hvanish, L.toMod.euler_eq_sum f hd,
    M.toMod.euler_eq_sum g he, Finset.sum_mul_sum, ← Finset.sum_product',
    ← Finset.sum_fiberwise_of_maps_to (g := fun ij : ℕ × ℕ => ij.1 + ij.2) hdeg]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [hsum n, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ij hij => ?_
  rw [← (Finset.mem_filter.mp hij).2, pow_add, Nat.cast_mul, mul_mul_mul_comm]

end SectionConjecture.Standard.Rosati
