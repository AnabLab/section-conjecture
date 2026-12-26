import Mathlib.Algebra.Central.Defs
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.RingTheory.SimpleRing.Defs
import Mathlib.RingTheory.Valuation.RamificationGroup
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.RingTheory.TensorProduct.Basic
import SectionConjecture.Standard.CompositeDecomposition
import SectionConjecture.Standard.LichtenbaumLocalGlobal
import TauCeti.FieldTheory.FunctionField.Basic

/-!
# The local–global principle for the Brauer group of a p-adic function field

Pop's theorem on the Brauer group of a function field in one variable over a finite extension of
`ℚ_p`, in terms of central simple algebras.
-/

open _root_.ValuationSubring
open scoped TensorProduct

namespace SectionConjecture.Standard

/-- **Standard result.** F. Pop and J. Stix, *Arithmetic in the fundamental group of a p-adic
curve: On the p-adic section conjecture for curves*, arXiv:1111.1354v1, Theorem 20 (§4.1, p. 14),
which is F. Pop, *Galoissche Kennzeichnung p-adisch abgeschlossener Körper*, J. reine angew. Math.
392 (1988), Theorem 4.5. Let `M` be a function field of transcendence degree one over a finite
extension `k` of `ℚ_p`. Then the restriction `Br(M) → ∏_{w | v} Br(M^h_w)` is injective, the
product over all valuations `w` of `M`, of any rank, that prolong the `p`-adic valuation `v` of `k`.

In terms of algebras: a central simple `M`-algebra `A` is a matrix algebra over `M` if
`A ⊗_M M^h_w` is a matrix algebra over `M^h_w` for every `w`. Let `L` be an algebraic closure of
`M`. Every `w` is the restriction of a valuation ring `W` of `L`, and `M^h_w` is the decomposition
field of `W` over `M` (A. J. Engler and A. Prestel, *Valued Fields*, §5.2). The valuation ring `W`
lies over `v` when it contains `ℤ_p` and not `1/p`.

The source cites Pop for the theorem and sketches an argument (§4.1). For a smooth projective curve
`X/k` with function field `K`, the perfect pairing `Br(X) × Pic(X) → Br(k)` (S. Lichtenbaum,
*Duality theorems for curves over p-adic fields*, Invent. Math. 7 (1969), §5, Theorem 4) shows that
`Br(X) → ∏_a Br(κ(a))`, over the closed points `a` of `X`, is injective. So a nonzero class of
`Br(X)` is nonzero near some closed point of the special fibre of every model of `X`. By Proposition
18 and compactness, in the limit over the models, `Br(X) → ∏_{w | v} Br(K^h_w)` is injective. The
theorem for `Br(M)` is stated as a generalization, obtained "by taking limits", without details.

Alternatively: let `X` be the smooth projective curve of `M` over its constant field. For `a ∈ X`
closed, the composite of `a` and `v` lies over `v` and has the decomposition group of `a`. So `A`
splits over every `M^h_a`; hence it is unramified, that is in `Br(X)`, and vanishes at every `a`.
It is zero, as the pairing has trivial left kernel.

Searched Mathlib, openai/math, TauCeti and the other pinned dependencies for local–global
principles for the Brauer groups of function fields and for Lichtenbaum's duality: none is
formalized.
Proof: from `exists_le_decompositionSubgroup_eq` and
`exists_matrix_algEquiv_of_forall_closedPoint`. -/
theorem exists_matrix_algEquiv_of_forall_decompositionField (p : ℕ) [Fact p.Prime] (k : Type)
    [Field k] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] (M : Type) [Field M] [Algebra k M]
    (hM : TauCeti.IsFunctionField k M) (L : Type) [Field L] [Algebra M L] [IsAlgClosure M L]
    (A : Type) [Ring A] [Algebra M A] [FiniteDimensional M A] [Algebra.IsCentral M A]
    [IsSimpleRing A]
    (h : ∀ W : ValuationSubring L,
      (∀ a : ℚ_[p], ‖a‖ ≤ 1 → algebraMap M L (algebraMap k M (algebraMap ℚ_[p] k a)) ∈ W) →
      (p : L)⁻¹ ∉ W →
      ∃ n : ℕ, Nonempty (IntermediateField.fixedField (decompositionSubgroup M W) ⊗[M] A
        ≃ₐ[IntermediateField.fixedField (decompositionSubgroup M W)]
          Matrix (Fin n) (Fin n) (IntermediateField.fixedField (decompositionSubgroup M W)))) :
    ∃ n : ℕ, Nonempty (A ≃ₐ[M] Matrix (Fin n) (Fin n) M) := by
  have : Algebra.IsAlgebraic M L := IsAlgClosure.isAlgebraic
  refine exists_matrix_algEquiv_of_forall_closedPoint p k M hM L A fun W₀ hk hW₀ ↦ ?_
  obtain ⟨W, -, hZp, hp, hD⟩ := exists_le_decompositionSubgroup_eq p k M hM L W₀ hk hW₀
  rw [← hD]
  exact h W hZp hp

end SectionConjecture.Standard
