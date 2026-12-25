import SectionConjecture.PartI.RetainedFactor

/-!
# The deck action on the factors `F_n`

Draft §7, layerfinite.tex l.101–110 (proof of Proposition 7.2): the deck transformations of the
cover act on the factor `F_n` of `J_n` cut out by the retained endomorphism `E_n`
(`CoverTower.exists_factor`), compatibly with `a : J_n → F_n`, and an element of the group ring
that kills `retainedNum` acts on `F_n` as `0`. This is what makes the coordinates of the image of
the cover space in `∏_σ F_n^σ` carry the retained characters only.
-/

noncomputable section

namespace SectionConjecture

open AlgebraicGeometry CategoryTheory TauCeti TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.AbelianVariety

variable {K F : Type} [Field K] [Field F] [Algebra K F]

local notation "K̄" => AlgebraicClosure K

namespace CoverTower

variable {f : GK K F → Pi1 K F} {p : ℕ} [Fact p.Prime] (𝒞 : CoverTower f p)

/-- **The factor `F_n` inherits the deck action** (layerfinite.tex l.101–110). Let `F_n` be a
factor of `J_n` with `a : J_n → F_n` surjective, `i : F_n → J_n` a closed immersion and
`(i ∘ a)_{K̄} = E_n`, the retained endomorphism. Then the deck action `ρ` of `T_n` on `J_n`
over `K̄` (through `𝒞.τ n` and `autAction`) descends to an action `β` on `F_n` over `K̄` with
`β(t) ∘ a = a ∘ ρ(t)`, and every element of `ℤ[T_n]` that kills `retainedNum` acts on `F_n`
as `0`.

Proof:
* `ρ(t)` commutes with `E_n`, the image of `retainedNum` in the commutative ring `ℤ[T_n]`. So
  `ρ(t) ∘ i` maps `F_n` into the image of `E_n`, which is `i(F_n)`. As `F_{n,K̄}` is reduced,
  it factors through the closed immersion `i` (Stacks 0356, `IsClosedImmersion.lift`; compare
  the private `lift_abelian_closed_immersion` in PartI/SplitField/Image.lean) as `i ∘ β(t)`. Then
  `i ∘ β(t) ∘ a = ρ(t) ∘ E_n = E_n ∘ ρ(t) = i ∘ a ∘ ρ(t)`, and `i` is a monomorphism, so
  `β(t) ∘ a = a ∘ ρ(t)`. This determines `β(t)`, as `a` is an epimorphism, so `β` is a
  homomorphism.
* `a ∘ i = [N]` with `N = |T_n|` (`AbelianVariety.comp_eq_mulBy_of_mul_self` and
  `retainedEnd_mul_self`). If `r · retainedNum = 0` then `ρ(r) ∘ i ∘ a = ρ(r) ∘ E_n = 0`, so
  `ρ(r) ∘ i = 0` as `a` is an epimorphism, and `β(r) ∘ [N] = β(r) ∘ a ∘ i = a ∘ ρ(r) ∘ i = 0`.
  As `[N]` is an isogeny in characteristic `0`, `β(r) = 0`.

The base changes of `a` and `i` to `K̄` are again surjective and a closed immersion. -/
theorem exists_factorAction [CharZero K] (ℋ : Set (Submodule ℤ_[p] 𝒞.T)) (n : ℕ)
    (Fn : AbelianVariety K) (a : (𝒞.𝒥 n).J ⟶ Fn) (i : Fn ⟶ (𝒞.𝒥 n).J)
    (ha : AlgebraicGeometry.Surjective (Hom.toOverHom a).left)
    (hi : IsClosedImmersion (Hom.toOverHom i).left)
    (hai : Hom.baseChange (a ≫ i) K̄ = End.toHom (𝒞.retainedEnd ℋ n)) :
    haveI := 𝒞.finite_deck n
    letI := Fintype.ofFinite (𝒞.Deck n)
    ∃ β : 𝒞.Deck n →* AbelianVariety.End (Fn.baseChange K̄),
      (∀ t, Hom.baseChange a K̄ ≫ End.toHom (β t) =
        End.toHom ((𝒞.𝒥 n).autAction K̄ (𝒞.c₀ n) (𝒞.τ n t)) ≫ Hom.baseChange a K̄) ∧
      ∀ r : MonoidAlgebra ℤ (𝒞.Deck n),
        r * GroupRing.retainedNum p n (𝒞.levelSubgroups ℋ n) = 0 →
          MonoidAlgebra.lift ℤ (AbelianVariety.End (Fn.baseChange K̄)) (𝒞.Deck n) β r = 0 := by
  sorry

end CoverTower

end SectionConjecture
