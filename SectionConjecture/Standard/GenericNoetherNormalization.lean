import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs

/-!
# Generic Noether normalization

Let `A` be a domain and `B` a finitely generated `A`-algebra into which `A` injects. After
inverting a nonzero element of `A`, the algebra `B` becomes finite over a polynomial ring over `A`.
-/

namespace SectionConjecture.Standard

/-- **Standard result.** Generic Noether normalization. Let `A` be a domain and `A → B` an
injective ring map of finite type. Then there are elements `t₁, …, t_d` of `B`, algebraically
independent over `A`, and a nonzero `f ∈ A` such that `B_f` is finite over `A_f[t₁, …, t_d]`.
As `B` is of finite type over `A`, this says that every `x ∈ B` has a multiple `f ^ m • x` that is
integral over `A[t₁, …, t_d]`, which is the form stated here.

This is [Stacks, Tag 07NA] (Lemma 10.115.7): there is a factorization
`A → A[t₁, …, t_d] → B' → B` by injective maps with `B'` finite over `A[t₁, …, t_d]` and
`B'_f ≅ B_f` for some nonzero `f ∈ A`.

Searched Mathlib (`Mathlib.RingTheory.NoetherNormalization` has Noether normalization over a
field only), TauCeti, openai/math and this project for a version over a domain: none found.
This needs further decomposition. -/
theorem exists_algebraicIndependent_isIntegral_smul (A B : Type*) [CommRing A] [IsDomain A]
    [CommRing B] [Algebra A B] [FaithfulSMul A B] [Algebra.FiniteType A B] :
    ∃ (d : ℕ) (t : Fin d → B) (f : A), f ≠ 0 ∧ AlgebraicIndependent A t ∧
      ∀ x : B, ∃ m : ℕ, IsIntegral (Algebra.adjoin A (Set.range t)) (f ^ m • x) := by
  sorry

end SectionConjecture.Standard
