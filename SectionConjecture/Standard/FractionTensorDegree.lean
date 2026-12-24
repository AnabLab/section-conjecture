import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# The degree of a finite extension after extending the constants

Let `E ⊆ E'` be a finite extension of fields over `K`, and `k/K` a field such that `k ⊗_K E'` is a
domain, with fraction field `L'`; let `L` be the fraction field of `k ⊗_K E`. Then `L'` has degree
`[E' : E]` over `L`. For curves this says that `[k(Y) : k(X)] = [K(Y) : K(X)]` for a map `Y → X` of
geometrically integral curves over `K`.
-/

namespace SectionConjecture

open scoped TensorProduct

variable {K k E E' L L' : Type} [Field K] [Field k] [Algebra K k]
  [Field E] [Algebra K E] [Field E'] [Algebra K E'] [Algebra E E'] [IsScalarTower K E E']
  [Field L] [Algebra (k ⊗[K] E) L] [IsFractionRing (k ⊗[K] E) L]
  [Field L'] [Algebra (k ⊗[K] E') L'] [IsFractionRing (k ⊗[K] E') L']

/-- **Standard result.** Let `E ⊆ E'` be a finite extension of fields over `K` and `k/K` a field,
and let `L`, `L'` be fraction fields of `k ⊗_K E` and `k ⊗_K E'`, with an inclusion `L → L'`
extending `k ⊗_K E → k ⊗_K E'`. Then `[L' : L] = [E' : E]`.

Proof: `k ⊗_K E' = (k ⊗_K E) ⊗_E E'` is free of rank `[E' : E]` over `k ⊗_K E`. Localizing at the
nonzero elements of `k ⊗_K E` gives `L ⊗_E E'`, a domain (it lies in `L'`) of finite dimension over
the field `L`, hence a field containing `k ⊗_K E'`, hence equal to `L'`. This is the statement that
`k` and `E'` are linearly disjoint over `K` and therefore `kE'` has degree `[E' : E]` over `kE`
(S. Lang, *Algebra*, Graduate Texts in Mathematics 211, Springer, 2002, Ch. VIII, §3, "Linearly
disjoint extensions").

Searched: Mathlib, openai/math and TauCeti have the base change of ranks along tensor products
(`Module.finrank_baseChange`) and along localizations
(`Module.finrank_of_isLocalizedModule_of_free`), but not this statement. -/
theorem finrank_fractionRing_tensor [FiniteDimensional E E'] [Algebra L L']
    (hc : ∀ z : k ⊗[K] E, algebraMap L L' (algebraMap (k ⊗[K] E) L z) =
      algebraMap (k ⊗[K] E') L'
        (Algebra.TensorProduct.map (AlgHom.id k k) (IsScalarTower.toAlgHom K E E') z)) :
    Module.finrank L L' = Module.finrank E E' := by
  sorry

end SectionConjecture
