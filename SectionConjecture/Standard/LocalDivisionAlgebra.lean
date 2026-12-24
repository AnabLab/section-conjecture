import Mathlib.Algebra.Central.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.NumberTheory.Padics.PadicNumbers
import SectionConjecture.Standard.CyclicDivisionAlgebra

/-!
# Central division algebras over p-adic fields

A finite extension `k` of `ℚ_p` has a central division algebra of every degree `n`: the class
of invariant `1/n` in `Br(k) ≅ ℚ/ℤ` has index `n`.
-/

namespace SectionConjecture.Standard

/-- **Standard result.** A finite extension `k` of `ℚ_p` has, for every `n ≥ 1`, a central
division `k`-algebra of dimension `n²`. The invariant is an isomorphism `Br(k) ≅ ℚ/ℤ`
(I. Reiner, *Maximal Orders*, Theorem 31.8; J.-P. Serre, *Local Fields*, Chapter XIII,
§3), and over a local field the index of a class equals its order (R. S. Pierce,
*Associative Algebras*, GTM 88, §17.10), so the class of invariant `1/n` is represented by a
division algebra of degree `n`.

Searched Mathlib, openai/math, TauCeti and the other pinned dependencies: Mathlib has
central simple algebras (`Algebra.IsCentral`) and TauCeti the cohomological Brauer group
of a local field with its invariant, but neither constructs central division algebras of a
given degree over a local field. -/
theorem exists_centralDivisionAlgebra_finrank_eq_sq (p : ℕ) [Fact p.Prime] (k : Type)
    [Field k] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] (n : ℕ) (hn : 0 < n) :
    ∃ (D : Type) (_ : DivisionRing D) (_ : Algebra k D), Algebra.IsCentral k D ∧
      FiniteDimensional k D ∧ Module.finrank k D = n ^ 2 := by
  let := TauCeti.finiteExtensionValuativeRel ℚ_[p] k
  let := TauCeti.finiteExtensionNormedFieldTopology ℚ_[p] k
  have := TauCeti.finiteExtension_isNonarchimedeanLocalField ℚ_[p] k
  exact exists_centralDivisionAlgebra_finrank_eq_sq_of_isNonarchimedeanLocalField k hn

end SectionConjecture.Standard
