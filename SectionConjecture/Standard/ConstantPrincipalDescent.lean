import SectionConjecture.PartI.ConstantConorm

/-!
# Principal divisors descend along an extension of the constants

Input of `CoverTower.abelSum_eq_zero_iff_of_zQuotientHom` (`PartI/KummerGraphNorm.lean`, through
`ConstantExtension.exists_principal_of_abelSum_eq_zero` in `PartI/LevelCoverPicard.lean`). Let
`E/K` be a function field of one variable over an algebraically closed field `K`, `k/K` any field
extension and `L = Frac(k ⊗_K E)`. Every place `q` of `E` has degree one, so it prolongs to a
unique place `Q_q` of `L` (`ConstantExtension.exists_isConstantPlace`,
`ConstantExtension.IsConstantPlace.eq`), and the conorm of a divisor `D` of `E` is `∑ D(q) Q_q`.

* `ConstantExtension.exists_principal_eq_of_principal_eq_mapDomain`: if the conorm of `D` is
  principal, then so is `D`. The Riemann–Roch spaces of conorms are compared in
  `PartI/ConstantConorm.lean`.
-/

namespace SectionConjecture.ConstantExtension

open scoped TensorProduct
open TauCeti.AlgebraicGeometry (WeilDivisor)

variable {K E k L : Type} [Field K] [IsAlgClosed K] [Field E] [Algebra K E] [Field k]
  [Algebra K k] [Field L] [Algebra k L] [Algebra (k ⊗[K] E) L] [IsScalarTower k (k ⊗[K] E) L]
  [IsFractionRing (k ⊗[K] E) L]

/-- **Standard result.** **A divisor that becomes principal after an extension of the constants
was already principal.** Let `E/K` be a function field of one variable over an algebraically
closed field `K`, `k/K` any field extension and `L = Frac(k ⊗_K E)`, a function field over `k`.
Let `Q` send each place `q` of `E` to its prolongation `Q_q` to `L` (`IsConstantPlace`), so that
the conorm of a divisor `D` of `E` is `∑ D(q) Q_q`. If this conorm is principal, then `D` is
principal. Geometrically: for the curve `X/K` with function field `E`, the pullback
`Pic(X) → Pic(X_k)` is injective. This is the Stacks Project, Lemma 33.30.3 (Tag 0CC5):
`Pic(X) → Pic(X_{k'})` is injective for every field extension `k'/k` when `X` is quasi-compact
and quasi-separated and `H⁰(X, 𝒪_X)` is semi-local. For algebraic extensions of the constants it
is H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
Theorem 3.6.3(f).

Flat base change gives `L(Con D) = k ⊗_K L(D)` (R. Hartshorne, *Algebraic Geometry*, GTM 52,
Springer, 1977, Proposition III.9.3), proved in `PartI/ConstantConorm.lean`. If `Con D = div f`,
then `f⁻¹ ∈ L(Con D)` and `f ∈ L(Con (-D))`, so there are nonzero `h₁ ∈ L(D)` and `h₂ ∈ L(-D)`.
Their product has no poles, so it is a constant, and `D = div h₁⁻¹`.

Searched for a Lean proof: TauCeti treats only finite separable extensions of the constants
(`TauCeti.conormClassGroup_injective_of_constantCompositum_eq_top`), Mathlib has no divisors of
function fields, and this repository compared Riemann–Roch spaces after an arbitrary extension of
the constants only for multiples of a pole divisor (`ConstantExtension.dim_poles`).
Proof: from `ConstantExtension.exists_ne_zero_mem_riemannRochSpace`. -/
theorem exists_principal_eq_of_principal_eq_mapDomain (hE : TauCeti.IsFunctionField K E)
    (hL : TauCeti.IsFunctionField k L) (Q : TauCeti.Place K E → TauCeti.Place k L)
    (hQ : ∀ q, IsConstantPlace q (Q q)) (D : TauCeti.Divisor K E) (f : Lˣ)
    (hf : TauCeti.Divisor.principal hL f = Finsupp.mapDomain Q D) :
    ∃ g : Eˣ, TauCeti.Divisor.principal hE g = D := by
  have hneg : Finsupp.mapDomain Q (-D) = -Finsupp.mapDomain Q D :=
    map_neg (Finsupp.mapDomain.addMonoidHom Q) D
  have h₁ : ((f⁻¹ : Lˣ) : L) ∈ TauCeti.riemannRochSpace (Finsupp.mapDomain Q D) := by
    rw [TauCeti.mem_riemannRochSpace_iff_neg_le_ord (Units.ne_zero _), ← hf]
    intro P
    rw [TauCeti.Divisor.coeff_principal, Units.val_inv_eq_inv_val, P.ord_inv]
  have h₂ : (f : L) ∈ TauCeti.riemannRochSpace (Finsupp.mapDomain Q (-D)) := by
    rw [TauCeti.mem_riemannRochSpace_iff_neg_le_ord (Units.ne_zero _), hneg, ← hf]
    intro P
    rw [WeilDivisor.coeff_neg, TauCeti.Divisor.coeff_principal, neg_neg]
  obtain ⟨g₁, hg₁0, hg₁⟩ := exists_ne_zero_mem_riemannRochSpace hE hL hQ h₁ (Units.ne_zero _)
  obtain ⟨g₂, hg₂0, hg₂⟩ := exists_ne_zero_mem_riemannRochSpace hE hL hQ h₂ (Units.ne_zero _)
  have h₁₂ := TauCeti.mul_mem_riemannRochSpace_add hg₁ hg₂
  rw [add_neg_cancel, TauCeti.mem_riemannRochSpace_zero_iff hE] at h₁₂
  refine ⟨(Units.mk0 g₁ hg₁0)⁻¹, WeilDivisor.ext fun q ↦ ?_⟩
  have h₀ := q.ord_eq_zero_of_isAlgebraic (mem_algebraicClosure_iff.mp h₁₂)
  rw [q.ord_mul hg₁0 hg₂0] at h₀
  have a₁ := (TauCeti.mem_riemannRochSpace_iff_neg_le_ord hg₁0).mp hg₁ q
  have a₂ := (TauCeti.mem_riemannRochSpace_iff_neg_le_ord hg₂0).mp hg₂ q
  rw [WeilDivisor.coeff_neg, neg_neg] at a₂
  rw [TauCeti.Divisor.coeff_principal, Units.val_inv_eq_inv_val, Units.val_mk0, q.ord_inv]
  omega

end SectionConjecture.ConstantExtension
