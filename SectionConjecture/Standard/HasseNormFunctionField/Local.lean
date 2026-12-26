import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Valuation.RamificationGroup
import SectionConjecture.Standard.HasseNormFunctionField.FactorSet

/-!
# Local splitting of a factor set

Tate, *Global class field theory*, §9.6. At a place use the image of
the decomposition group in the finite Galois group. A local cochain
only uses the restriction of an automorphism to the finite extension.
Its values may initially lie anywhere in the algebraic closure.
-/

set_option autoImplicit false

namespace SectionConjecture.Standard.HasseNorm

open IntermediateField

variable {K Λ : Type} [Field K] [Field Λ] [Algebra K Λ]
    {L : IntermediateField K Λ} [FiniteDimensional K L] [IsGalois K L]

/-- The restriction of the factor set to D is the coboundary of b.
Values outside the restriction image can be filled with one. -/
def FactorSet.SplitBy (f : FactorSet K L) (D : Subgroup Gal(Λ/K)) (b : Gal(L/K) → Λ) :
    Prop :=
  (∀ g, b g ≠ 0) ∧ ∀ g ∈ D, ∀ h ∈ D,
    b (g.restrictNormal L) * g (b (h.restrictNormal L)) =
      (f.val (g.restrictNormal L) (h.restrictNormal L) : Λ) * b ((g * h).restrictNormal L)

/-- Local cyclic norm calculation (Tate, *Global class field theory*, §9.6).
For the subgroup of order d in the cyclic group of order n, the generator
is the (n/d)-th power of the chosen generator. The restricted carry cocycle
is the carry cocycle for that subgroup. Use the successive partial products
of the conjugates of z to split it over the fixed field.
This needs further decomposition. -/
theorem Numbering.splitBy_of_norm (u : Numbering Gal(L/K)) {a : K} (ha : a ≠ 0)
    (D : Subgroup Gal(Λ/K)) (z : IntermediateField.adjoin (fixedField D) (L : Set Λ))
    (hz : Algebra.norm (fixedField D) z = algebraMap K (fixedField D) a) :
    ∃ b, (u.factor ha).SplitBy D b := by
  sorry

variable [IsAlgClosure K Λ]

/-- Remove the purely inseparable part of a local splitting (Tate,
*Global class field theory*, §9.6, applied to the prime-to-characteristic
part). A common characteristic power of the finitely many values of b
is separable. The group order also kills the class, via the product of
each row of f. Combine these two powers by Bézout. -/
theorem FactorSet.separable_splitBy (f : FactorSet K L) (D : Subgroup Gal(Λ/K))
    (hL : (Module.finrank K L : K) ≠ 0) {b : Gal(L/K) → Λ} (hb : f.SplitBy D b) :
    ∃ c, f.SplitBy D c ∧ ∀ g, IsSeparable K (c g) := by
  sorry

end SectionConjecture.Standard.HasseNorm
