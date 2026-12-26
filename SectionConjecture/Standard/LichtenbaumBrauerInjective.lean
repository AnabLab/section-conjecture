import Mathlib.Algebra.Azumaya.Defs
import Mathlib.Algebra.Central.Defs
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.SimpleRing.Defs
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.Valuation.ValuationSubring
import SectionConjecture.Curves.Places

/-!
# Lichtenbaum's theorem: an unramified Brauer class of a p-adic curve is determined by its values

Let `X` be a smooth proper geometrically integral curve over a finite extension `k` of `ℚ_p`. By
Lichtenbaum's duality between `Br(X)` and `Pic(X)`, the evaluation map `Br(X) → ∏_x Br(κ(x))`,
over the closed points `x` of `X`, is injective. We state this for central simple algebras over the
function field of `X` and Azumaya algebras over its valuation rings
(`exists_matrix_algEquiv_of_forall_isAzumaya`).
-/

open IsLocalRing
open scoped TensorProduct

namespace SectionConjecture.Standard

/-- **Standard result.** Lichtenbaum's theorem on the Brauer group of a curve over a `p`-adic field:
for a smooth proper geometrically integral curve `X` over a finite extension `k` of `ℚ_p`, the map
`Br(X) → ∏_x Br(κ(x))` that evaluates a class at the closed points `x` of `X` is injective.
S. Lichtenbaum, *Duality theorems for curves over p-adic fields*, Invent. Math. 7 (1969), 120–136,
§5, Theorem 4: the pairing `Br(X) × Pic(X) → Br(k) = ℚ/ℤ`, defined by the sum of the evaluation maps
`α ↦ cor (α(x))`, identifies `Br(X)` with the continuous dual of `Pic(X)`. The injectivity is the
vanishing of the left kernel; it is stated in this form in F. Pop and J. Stix, *Arithmetic in the
fundamental group of a p-adic curve: On the p-adic section conjecture for curves*,
arXiv:1111.1354v1, §4.1, (4.1) and (4.2).

**In terms of algebras.** Let `K` be the function field of `X`. The local rings of `X` at its closed
points are the valuation subrings `O ≠ K` of `K` that contain `k`. Let `A` be a central simple
`K`-algebra. The hypothesis says that for every closed point `x` there is an Azumaya algebra `B`
over `O = O_{X,x}` with generic fibre `A` whose closed fibre `κ(x) ⊗ B` is a matrix algebra. Then
the class of `A` lies in `Br(X)`: some Azumaya algebra over a nonempty open subset of `X` has
generic fibre `A`, and it can be glued with the algebras `B` at the finitely many remaining points.
The value of this class at `x` is the class of `κ(x) ⊗ B`, as `Br(O) → Br(K)` is injective
(M. Auslander and O. Goldman, *The Brauer group of a commutative ring*, Trans. Amer. Math. Soc. 97
(1960), 367–409), so it is zero. The conclusion is that the class of `A` in `Br(K)` is zero, that
is, that `A` is a matrix algebra. Conversely, every class of `Br(X)` with trivial values satisfies
the hypothesis: an Azumaya algebra over `X` that represents it gives `A` and the algebras `B`.

**Outline of a proof.** Let `F̄ = K k̄`, let `G` be the absolute Galois group of `k` and `J` the
Jacobian of `X`. By Tsen's theorem (`subsingleton_brauer_of_curve`) the class `α` of `A` is given by
a cocycle in `H²(G, F̄ˣ)`. As `α` is unramified, its divisor is a coboundary in `Div(X̄)`, and
`α` comes, up to a class of `Br(k)`, from some `b ∈ H¹(G, Pic(X̄))`, which is the image of a class
of `H¹(G, J)`. For a divisor `E` of degree zero on `X`, the value `α(E)` is the Tate pairing of
`b` with the class of `E` in `J(k)`; so `b` is orthogonal to `Pic⁰(X) ⊆ J(k)`. By Tate's duality
between `H¹(G, J)` and `J(k)`, `b` is a multiple of the class of the torsor `Pic¹`, which dies
in `H¹(G, Pic(X̄))`. So `α` comes from `Br(k)`. Its value at `x` is `[κ(x) : k] α`, so `α` is killed
by the index of `X`, and by the theorem of Roquette and Lichtenbaum (loc. cit., Theorem 3) the
classes of `Br(k)` killed by the index are those that vanish in `Br(K)`.

Searched Mathlib, openai/math, TauCeti, Stacks, ClassFieldTheory and this project for Lichtenbaum's
duality, for Brauer groups of curves and for Azumaya algebras: Mathlib defines Azumaya algebras and
the Brauer group of a field, but none has the Brauer group of a curve. This needs further
decomposition. -/
theorem exists_matrix_algEquiv_of_forall_isAzumaya (p : ℕ) [Fact p.Prime] (k : Type) [Field k]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] (K : Type) [Field K] [Algebra k K]
    (hK : IsCurveFunctionField k K) (A : Type) [Ring A] [Algebra K A] [FiniteDimensional K A]
    [Algebra.IsCentral K A] [IsSimpleRing A]
    (h : ∀ O : ValuationSubring K, (∀ a : k, algebraMap k K a ∈ O) → O ≠ ⊤ →
      ∃ (B : Type) (_ : Ring B) (_ : Algebra O B) (n : ℕ), IsAzumaya O B ∧
        Nonempty (K ⊗[O] B ≃ₐ[K] A) ∧
        Nonempty (ResidueField O ⊗[O] B ≃ₐ[ResidueField O]
          Matrix (Fin n) (Fin n) (ResidueField O))) :
    ∃ n : ℕ, Nonempty (A ≃ₐ[K] Matrix (Fin n) (Fin n) K) := by
  sorry

end SectionConjecture.Standard
