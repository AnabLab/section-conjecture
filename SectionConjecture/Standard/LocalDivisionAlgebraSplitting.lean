import Mathlib.Algebra.Central.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Splitting of central division algebras over p-adic fields

Let `k` be a finite extension of `ℚ_p` and `D` a central division `k`-algebra of degree `d`.
A finite extension `L/k` of degree divisible by `d` splits `D`: restriction `Br(k) → Br(L)`
multiplies invariants by `[L : k]`, and the invariant of `D` has order `d`. So `D ⊗_k L` is a
matrix algebra over `L`, and it has zero divisors as soon as `d > 1`.
-/

open scoped TensorProduct

namespace SectionConjecture.Standard

/-- **Standard result.** Let `k` be a finite extension of `ℚ_p`, `D` a central division
`k`-algebra of dimension `d²` with `d > 1`, and `L/k` a finite field extension whose degree is
divisible by `d`. Then `D ⊗_k L` is not a domain.

For a finite extension `L/k` of degree `n`, restriction `Br(k) → Br(L)` multiplies invariants
by `n`: `inv_L (Res x) = n · inv_k x` (J.-P. Serre, *Local Fields*, GTM 67, Chapter XIII, §3,
Proposition 7; so `L` splits every class whose order divides `n`, ibid., corollaries to
Proposition 7). Over a local field the order of the class of `D` equals its index `d`
(R. S. Pierce, *Associative Algebras*, GTM 88, §17.10). Hence `d ∣ n` gives
`D ⊗_k L ≅ M_d(L)`, which has nonzero nilpotent elements for `d > 1`.

Searched Mathlib, openai/math, TauCeti and the other pinned dependencies: Mathlib has central
simple algebras (`Algebra.IsCentral`), and TauCeti and this repository
(`SectionConjecture/Ported/TauCeti/Brauer/BaseChange.lean`,
`map_baseChange_eq_zero_of_finrank_dvd`) have the cohomological Brauer group of a local field
and its restriction to extensions of divisible degree, but nothing connects these cohomology
classes to the base change of central division algebras. -/
theorem not_isDomain_tensor_of_dvd_finrank (p : ℕ) [Fact p.Prime] (k : Type*) [Field k]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] (D : Type*) [DivisionRing D] [Algebra k D]
    [Algebra.IsCentral k D] [FiniteDimensional k D] (d : ℕ) (hd : 1 < d)
    (hD : Module.finrank k D = d ^ 2) (L : Type*) [Field L] [Algebra k L]
    [FiniteDimensional k L] (hL : d ∣ Module.finrank k L) :
    ¬ IsDomain (D ⊗[k] L) := by
  sorry

end SectionConjecture.Standard
