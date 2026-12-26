import SectionConjecture.PartI.ConstantPlace

/-!
# Principal divisors descend along an extension of the constants

Input of `CoverTower.abelSum_eq_zero_iff_of_zQuotientHom` (`PartI/KummerGraphNorm.lean`, through
`ConstantExtension.exists_principal_of_abelSum_eq_zero` in `PartI/LevelCoverPicard.lean`). Let
`E/K` be a function field of one variable over an algebraically closed field `K`, `k/K` any field
extension and `L = Frac(k ⊗_K E)`. Every place `q` of `E` has degree one, so it prolongs to a
unique place `Q_q` of `L` (`ConstantExtension.exists_isConstantPlace`,
`ConstantExtension.IsConstantPlace.eq`), and the conorm of a divisor `D` of `E` is `∑ D(q) Q_q`.

Stated with `sorry`:
* `ConstantExtension.exists_principal_eq_of_principal_eq_mapDomain`: if the conorm of `D` is
  principal, then so is `D`.
-/

namespace SectionConjecture.ConstantExtension

open scoped TensorProduct

variable {K E k L : Type} [Field K] [IsAlgClosed K] [Field E] [Algebra K E] [Field k]
  [Algebra K k] [Field L] [Algebra k L] [Algebra (k ⊗[K] E) L] [IsScalarTower k (k ⊗[K] E) L]
  [IsFractionRing (k ⊗[K] E) L]

/-- **Standard result.** **A divisor that becomes principal after an extension of the constants
was already principal.** Let `E/K` be a function field of one variable over an algebraically
closed field `K`, `k/K` any field extension and `L = Frac(k ⊗_K E)`, a function field over `k`.
Let `Q` send each place `q` of `E` to its prolongation `Q_q` to `L` (`IsConstantPlace`), so that
the conorm of a divisor `D` of `E` is `∑ D(q) Q_q`. If this conorm is principal, then `D` is
principal. Geometrically: for the curve `X/K` with function field `E`, the pullback
`Pic(X) → Pic(X_k)` is injective.

The conorm preserves degrees, and Riemann–Roch spaces: `L(Con D) = k ⊗_K L(D)` by flat base change
(R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Proposition III.9.3). If
`Con D = div f`, then `D` has degree zero and `ℓ(D) = ℓ(Con D) = ℓ(0) = 1`, and a nonzero
`h ∈ L(D)` has `div h + D ≥ 0` of degree zero, so `D = -div h`. For algebraic extensions of the
constants, `ℓ(Con D) = ℓ(D)` is H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed.,
GTM 254, Springer, 2009, Theorem 3.6.3(d), and the same argument applies.

Searched for a Lean proof: TauCeti treats only finite separable extensions of the constants
(`TauCeti.conormClassGroup_injective_of_constantCompositum_eq_top`), Mathlib has no divisors of
function fields, and this repository compares Riemann–Roch spaces after an arbitrary extension of
the constants only for multiples of a pole divisor (`ConstantExtension.dim_poles`).

This needs further decomposition. -/
theorem exists_principal_eq_of_principal_eq_mapDomain (hE : TauCeti.IsFunctionField K E)
    (hL : TauCeti.IsFunctionField k L) (Q : TauCeti.Place K E → TauCeti.Place k L)
    (hQ : ∀ q, IsConstantPlace q (Q q)) (D : TauCeti.Divisor K E) (f : Lˣ)
    (hf : TauCeti.Divisor.principal hL f = Finsupp.mapDomain Q D) :
    ∃ g : Eˣ, TauCeti.Divisor.principal hE g = D := by
  sorry

end SectionConjecture.ConstantExtension
