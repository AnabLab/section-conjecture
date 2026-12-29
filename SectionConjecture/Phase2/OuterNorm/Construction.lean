import SectionConjecture.Phase2.OuterNorm.ChooseCorrections
import SectionConjecture.Phase2.OuterNorm.ChooseFactors
import SectionConjecture.Phase2.OuterNorm.Divided

/-!
# A solution of the divided norm equations in the special fibre

For §5, `prop:arbitrary-roots`, of *The p-adic section conjecture*. The
two exceptional roots a and b of `1 + X^ℓ` have opposite multiplicities
in the two factors. At the remaining roots, forming the set S, the factors
agree by interpolation. The divided equations at a and b then determine
the two affine corrections up to choices of q-th roots.
-/

namespace SectionConjecture.Phase2.OuterNorm

open Polynomial

variable {k : Type*} [Field k] [IsAlgClosed k] {a b : k} {q d : ℕ}

/-- Existence of a special solution with the nonvanishing and degree
conditions needed for isolation. In the intended application the ordinary
nodes are the roots of D, the quotient of `1 + X^ℓ` by the two exceptional
linear factors. No separability of the q-th power map is needed. -/
theorem exists_special_solution (hab : a ≠ b) (hq : 2 < q) (S : Finset k)
    (ha : a ∉ S) (hb : b ∉ S) (hcard : S.card = d) :
    ∃ P₁ U₁ H₁ B c e : k[X],
      DividedSolution a b q d (∏ x ∈ S, (X - C x)) P₁ U₁ H₁ B ∧
      c.natDegree ≤ 1 ∧ e.natDegree ≤ 1 ∧
      ∀ x, x = a ∨ x = b →
        c.eval x ^ q = -(B.eval x ^ 2) ∧
        e.eval x * (P₁ + U₁).eval x = q * c.eval x ^ (q - 1) * H₁.eval x := by
  have hq0 : 0 < q := by omega
  obtain ⟨Q, R, hQ, hR, hQa, hQb, hRa, hRb, hcop, hdiv⟩ :=
    exists_gluing_factors hq0 S ha hb hcard
  have hd : (∏ x ∈ S, (X - C x)).natDegree = d := by
    change (Lagrange.nodal S id).natDegree = d
    rw [Lagrange.natDegree_nodal, hcard]
  obtain ⟨P₁, U₁, H₁, B, h⟩ := dividedSolution_of_factors hab hq
    (monic_prod_X_sub_C id S) hd hQ hR hQa hQb hRa hRb hcop hdiv
  obtain ⟨c, e, hc, he, hce⟩ := exists_corrections (H₁ := H₁) (B := B) hq0 hab h.sum
  exact ⟨P₁, U₁, H₁, B, c, e, h, hc, he, hce⟩

end SectionConjecture.Phase2.OuterNorm
