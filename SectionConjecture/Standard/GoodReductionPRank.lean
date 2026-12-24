import SectionConjecture.AbelianVarieties.GoodReduction
import SectionConjecture.Foundations.AbVarBridge
import TauCeti.AlgebraicGeometry.AbelianVariety.End.Basic
import TauCeti.AlgebraicGeometry.AbelianVariety.MorphismGroup

/-!
# The `p`-rank of an isogeny factor of kernels

Used in the conclusion of Proposition 3.1 (`prop:metrored`, metrodisks.tex l.218–237): "the
complement to the pullback of `J_Y` has potentially good reduction of `p`-rank zero […] The
isogeny decomposition specializes to an isogeny, since the maps and an inverse up to an integer
extend to the good models."

Over a discrete valuation ring, let `B` be an isogeny factor of `∏_i A_i` (`Σ_i s_i t_i = [N]`)
whose maps `t_i` land in the kernels of maps `r_i : A_i → C_i` that are surjective up to an
integer (`r_i u_i = [M_i]`). If each `A_i` and `C_i` have good models of the same `p`-rank,
the good model of `B` has `p`-rank zero (`pRank_eq_zero_of_sum_comp_eq`).

Searched Mathlib, TauCeti and openai/math for the `p`-rank of abelian varieties over fields of
characteristic `p` and its behaviour under isogeny: none has it. openai/math has the Néron
extension property of abelian schemes (`neron_extension_of_abelian_hom`), which is the first step
of the proof; the project uses it in `GoodModel.pRank_eq` (`GoodReductionUnique.lean`).
-/

namespace SectionConjecture.Standard

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped TauCeti.AlgebraicGeometry.AbelianVariety.Hom

variable {k : Type} [Field k]

/-- **Standard result.** Let `O ⊆ k` be a discrete valuation ring with fraction field `k`, and `p`
a prime. Let `B`, `A_i`, `C_i` (`i` in a finite set) be abelian varieties over `k`, with
homomorphisms `t_i : B → A_i`, `s_i : A_i → B`, `r_i : A_i → C_i` and `u_i : C_i → A_i` such that
`Σ_i s_i ∘ t_i = [N]` on `B` with `N > 0`, `r_i ∘ t_i = 0`, and `r_i ∘ u_i = [M_i]` with
`M_i > 0`. Suppose `A_i` and `C_i` have good models `𝒜_i`, `𝒞_i` over `O` whose special fibres
have the same `p`-rank. Then every good model of `B` over `O` has special fibre of `p`-rank zero.

Proof in the literature. By the Néron property of abelian schemes over a discrete valuation ring,
the homomorphisms extend uniquely to the good models, so the three relations hold on the special
fibres `B₀`, `A_{i,0}`, `C_{i,0}` (S. Bosch, W. Lütkebohmert, M. Raynaud, *Néron Models*,
Springer, 1990, §1.2, Definition 1 and Proposition 8). Over an algebraic closure `κ̄` of the
residue field, the Tate module `T_p` of the `κ̄`-points of an abelian variety is free of finite
rank, its rank being the `p`-rank (D. Mumford, *Abelian Varieties*, §4: `A[p^m](κ̄) ≅ (ℤ/p^m)^f`
with `f ≤ dim A` in characteristic `p`, and `(ℤ/p^m)^{2 dim A}` otherwise).
Since `T_p(r_{i,0}) ∘ T_p(u_{i,0}) = M_i`, the image of `T_p(r_{i,0})` has full rank, so its kernel
has rank `rank T_p A_{i,0} − rank T_p C_{i,0} = 0` and vanishes. The map
`(T_p(t_{i,0}))_i : T_p B₀ → ⊕_i T_p A_{i,0}` is injective, since `Σ_i T_p(s_{i,0})` composed with
it is multiplication by `N` on a torsion-free module, and it lands in `⊕_i ker T_p(r_{i,0}) = 0`.
So `T_p B₀ = 0`. -/
theorem pRank_eq_zero_of_sum_comp_eq (O : ValuationSubring k) [IsDiscreteValuationRing O]
    (p : ℕ) [Fact p.Prime] {B : AbelianVariety k} {ι : Type} [Fintype ι]
    {A C : ι → AbelianVariety k} (t : ∀ i, B ⟶ A i) (s : ∀ i, A i ⟶ B)
    (r : ∀ i, A i ⟶ C i) (u : ∀ i, C i ⟶ A i) {N : ℕ} (hN : 0 < N)
    (h : ∑ i, AbelianVariety.End.ofHom (t i ≫ s i) = (N : AbelianVariety.End B))
    (htr : ∀ i, t i ≫ r i = 1) {M : ι → ℕ} (hM : ∀ i, 0 < M i)
    (hur : ∀ i, AbelianVariety.End.ofHom (u i ≫ r i) = (M i : AbelianVariety.End (C i)))
    (𝒜 : ∀ i, (ofTC (A i)).GoodModel O) (𝒞 : ∀ i, (ofTC (C i)).GoodModel O)
    (hAC : ∀ i, (𝒜 i).pRank p = (𝒞 i).pRank p) (ℬ : (ofTC B).GoodModel O) :
    ℬ.pRank p = 0 := by
  sorry

end SectionConjecture.Standard
