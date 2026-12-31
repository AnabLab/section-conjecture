import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Lagrange

/-!
# Choosing the affine corrections in the special fibre

For §5, `prop:arbitrary-roots`, of *The p-adic section conjecture*, the
two divided equations at a and b prescribe values of two polynomials
of degree at most one. The coefficient q may vanish in the residue field.
-/

set_option autoImplicit false

namespace SectionConjecture.Phase2.OuterNorm

open Polynomial

variable {k : Type*} [Field k] {a b : k}

/-- Interpolate the values of a function at two distinct points. -/
private theorem interpolate_endpoints (hab : a ≠ b) (f : k → k) :
    ∃ g : k[X], g.natDegree ≤ 1 ∧ ∀ x, x = a ∨ x = b → g.eval x = f x := by
  classical
  let S : Finset k := {a, b}
  have hcard : S.card = 2 := Finset.card_pair_eq_two_iff.mpr hab
  refine ⟨Lagrange.interpolate S id f, natDegree_le_iff_degree_le.mpr ?_, fun x hx ↦ ?_⟩
  · have h := Lagrange.degree_interpolate_le (s := S) (v := id) f
      Function.injective_id.injOn
    rw [hcard] at h
    exact h
  · have hxS : x ∈ S := by simpa only [S, Finset.mem_insert, Finset.mem_singleton] using hx
    exact Lagrange.eval_interpolate_at_node (v := id) f Function.injective_id.injOn hxS

/-- Choose the correction c by taking roots at the two exceptional nodes.
Then the equation for e is linear with a nonzero coefficient at each node.
This construction also works when the characteristic divides q. -/
theorem exists_corrections [IsAlgClosed k] {q : ℕ} {P₁ U₁ H₁ B : k[X]}
    (hq : 0 < q) (hab : a ≠ b)
    (hs : ∀ x, x = a ∨ x = b → (P₁ + U₁).eval x ≠ 0) :
    ∃ c e : k[X], c.natDegree ≤ 1 ∧ e.natDegree ≤ 1 ∧
      ∀ x, x = a ∨ x = b →
        c.eval x ^ q = -(B.eval x ^ 2) ∧
        e.eval x * (P₁ + U₁).eval x = q * c.eval x ^ (q - 1) * H₁.eval x := by
  obtain ⟨r, hr⟩ := Classical.axiomOfChoice fun x : k ↦
    IsAlgClosed.exists_pow_nat_eq (-(B.eval x ^ 2)) hq
  obtain ⟨c, hc, hcx⟩ := interpolate_endpoints hab r
  obtain ⟨e, he, hex⟩ := interpolate_endpoints hab fun x ↦
    (q * c.eval x ^ (q - 1) * H₁.eval x) / (P₁ + U₁).eval x
  refine ⟨c, e, hc, he, fun x hx ↦ ⟨?_, ?_⟩⟩
  · rw [hcx x hx, hr x]
  · rw [hex x hx, div_mul_cancel₀ _ (hs x hx)]

end SectionConjecture.Phase2.OuterNorm
