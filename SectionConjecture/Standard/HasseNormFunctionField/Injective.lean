import SectionConjecture.Standard.HasseNormFunctionField.Local
import TauCeti.FieldTheory.FunctionField.Basic

/-!
# Brauer injectivity for global function fields
-/

set_option autoImplicit false

namespace SectionConjecture.Standard.HasseNorm

open _root_.ValuationSubring

/-- **Standard result.** The injective part of the Albert–Brauer–Hasse–Noether
theorem for global function fields, in terms of finite Galois factor sets
(W. Hürlimann, *A short proof of the Albert-Brauer-Hasse-Noether theorem*,
Astérisque 209 (1992), (2.4) and Theorem 4, and
Tate, *Global class field theory*, §9.6). The local cochains factor through
a finite quotient and have separable values, so the inflated class restricts
to zero at every decomposition group. Global injectivity and inflation
injectivity (Hilbert 90) then give a splitting over L.

Searched Mathlib, TauCeti, openai/math, ClassFieldTheory and this project.
The global reciprocity results found there require number fields.
This needs further decomposition. -/
theorem FactorSet.splits_of_local (k K : Type) [Field k] [Finite k] [Field K]
    [Algebra k K] (hK : TauCeti.IsFunctionField k K) (Λ : Type) [Field Λ] [Algebra K Λ]
    [IsAlgClosure K Λ] (L : IntermediateField K Λ) [FiniteDimensional K L] [IsGalois K L]
    (f : FactorSet K L)
    (h : ∀ w : ValuationSubring Λ, w ≠ ⊤ →
      ∃ b, f.SplitBy (decompositionSubgroup K w) b ∧ ∀ g, IsSeparable K (b g)) :
    f.Splits := by
  sorry

end SectionConjecture.Standard.HasseNorm
