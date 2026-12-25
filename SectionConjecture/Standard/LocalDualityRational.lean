import Mathlib.FieldTheory.AbsoluteGaloisGroup
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.RepresentationTheory.Homological.ContCohomology.Basic

/-!
# Local Tate duality in degree two, rationally

Let `k` be a finite extension of `ℚ_ℓ` and `H = G_L` an open subgroup of `G_k`, for a finite
extension `L` of `k`. For a finite dimensional continuous `ℚ_p`-representation `W` of `G_L`
(`p` may equal `ℓ`), local Tate duality identifies `H²(L, W)` with the dual of `H⁰(L, W^*(1))`.
So `H²(L, W) = 0` when `W ≅ W^*(1)` through a nondegenerate pairing `W × W → ℚ_p(1)` and `W` has
no nonzero invariants (`subsingleton_continuousCohomology_two_of_selfDual`).

The draft uses this for `W = V_p J`, the rational Tate module of the Jacobian of a curve over `L`,
with the Weil pairing (draft §5, splitglobal.tex l.340–344, "The canonical polarization identifies
the dual. Moreover `H⁰(L_{j,w}, V_p J_n) = 0` by finiteness of local torsion, and
`H²(L_{j,w}, V_p J_n) = 0` by duality"), in `exists_resGeomTwist_ne_zero`
(`PartI/LocalPDOpen.lean`).
-/

namespace SectionConjecture.Standard

/-- **Standard result.** Local Tate duality in degree two, for `ℚ_p`-coefficients. Let `k` be a
finite extension of `ℚ_ℓ`, `H` an open subgroup of `G_k` (the absolute Galois group of a finite
extension `L` of `k`), and `W` a finite dimensional continuous `ℚ_p`-representation of `H`, for
primes `ℓ` and `p`, possibly equal. Suppose that `W` carries a nondegenerate bilinear form
`B : W × W → ℚ_p` with `B (h v) (h w) = χ(h) B v w` for the `p`-adic cyclotomic character `χ`, and
that no nonzero vector of `W` is fixed by `H`. Then `H²(H, W) = 0`.

The form identifies `W` with `W^*(1) = Hom(W, ℚ_p(1))` as representations of `H`, so
`H⁰(H, W^*(1)) ≅ W^H = 0`. By local Tate duality the cup product
`H²(L, W) × H⁰(L, W^*(1)) → H²(L, ℚ_p(1)) ≅ ℚ_p` is perfect, so `H²(L, W) = 0`. For finite
coefficients this is J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed.,
Springer, 2008, Theorem 7.2.6, and J.-P. Serre, *Galois Cohomology*, Ch. II, §5.2, Theorem 2; for
`ℚ_p`-coefficients pass to the limit over `T/p^m` for an `H`-stable lattice `T` and tensor with
`ℚ` (U. Jannsen, *Continuous étale cohomology*, Math. Ann. 280 (1988), 207–245, §2–3; J. Tate,
*Relations between `K₂` and Galois cohomology*, Invent. Math. 36 (1976), 257–274, §2).

Searched Mathlib, TauCeti and openai/math for a Lean proof: none has local Tate duality for the
Galois group of a local field, with finite or `ℚ_p`-coefficients. TauCeti has Tate's finiteness
and `cd_p G_k = 2` (`Standard.local_cohomologicalDimensionAt_le_two`), and the Euler
characteristic formula (`Standard/LocalGaloisCohomology.lean`), but no duality pairing. This needs
further decomposition. -/
theorem subsingleton_continuousCohomology_two_of_selfDual (ℓ : ℕ) [Fact ℓ.Prime] (k : Type)
    [Field k] [Algebra ℚ_[ℓ] k] [FiniteDimensional ℚ_[ℓ] k] (p : ℕ) [Fact p.Prime]
    (H : Subgroup (Field.absoluteGaloisGroup k))
    (hH : IsOpen (H : Set (Field.absoluteGaloisGroup k)))
    (W : TopRep.{0} ℚ_[p] H) [FiniteDimensional ℚ_[p] W.V] [T2Space W.V]
    (hWc : Continuous fun x : H × W.V ↦ W.ρ x.1 x.2)
    (B : W.V →ₗ[ℚ_[p]] W.V →ₗ[ℚ_[p]] ℚ_[p]) (hB : Function.Injective B)
    (hBH : ∀ (h : H) (v w : W.V), B (W.ρ h v) (W.ρ h w) =
      (((cyclotomicCharacter (AlgebraicClosure k) p
        (AlgEquiv.toRingEquiv (h : Field.absoluteGaloisGroup k)) : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) *
          B v w)
    (hW0 : ∀ w : W.V, (∀ h : H, W.ρ h w = w) → w = 0) :
    Subsingleton (continuousCohomology 2 W) := by
  sorry

end SectionConjecture.Standard
