import SectionConjecture.AbelianVarieties.GoodReduction
import SectionConjecture.AbelianVarieties.GoodReductionIsogeny
import SectionConjecture.Foundations.AbVarBridge
import TauCeti.AlgebraicGeometry.AbelianVariety.End.Basic

/-!
# Good reduction passes to isogeny factors (S2 of Lemma 4.1, #871)

Standard result S2 of the plan for Lemma 4.1 (`lem:splitgood`, #716 and #868): over a discrete
valuation ring, if `Σ_i s_i t_i = [N]` on `B` with `N ≠ 0`, for homomorphisms `t_i : B → A_i`
and `s_i : A_i → B`, and every `A_i` has good reduction, then so does `B`.

The proof does not use the Néron–Ogg–Shafarevich criterion. With `A = ∏ A_i`, `t = (t_i)` and
`s = Σ s_i`, `B` is a retract of the quotient of `A` by the finite subgroup `ker s ∩ A[N]`, and
good reduction passes to such quotients and to retracts
(`AbelianVarieties/GoodReductionIsogeny.lean`, `hasGoodReduction_of_comp_eq_pow`).
-/

noncomputable section

namespace SectionConjecture.Standard

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry

variable {k : Type} [Field k]

/-- **Standard result.** (S2 of Lemma 4.1.) Let `O ⊆ k` be a discrete valuation ring with
fraction field `k`, `B` and `A_i` (`i` in a finite set) abelian varieties over `k`, and
`t_i : B → A_i`, `s_i : A_i → B` homomorphisms with `Σ_i s_i ∘ t_i = [N]` on `B` for some
`N > 0`. If every `A_i` has good reduction over `O`, then so does `B`.

In the literature this follows from the Néron–Ogg–Shafarevich criterion: J.-P. Serre, J. Tate,
*Good reduction of abelian varieties*, Ann. of Math. 88 (1968), §1, Theorem 1 and Corollary 2.
Here `t = (t_i) : B → ∏ A_i` and `s = Σ s_i` satisfy `t ≫ s = [N]`
(`exists_hasGoodReduction_comp_eq_prod`), and `hasGoodReduction_of_comp_eq_pow` applies. -/
theorem hasGoodReduction_of_sum_comp_eq (O : ValuationSubring k) [IsDiscreteValuationRing O]
    {B : AbelianVariety k} {ι : Type} [Fintype ι] {A : ι → AbelianVariety k}
    (t : ∀ i, B ⟶ A i) (s : ∀ i, A i ⟶ B) {N : ℕ} (hN : 0 < N)
    (h : ∑ i, AbelianVariety.End.ofHom (t i ≫ s i) = (N : AbelianVariety.End B))
    (hA : ∀ i, (ofTC (A i)).HasGoodReduction O) :
    (ofTC B).HasGoodReduction O := by
  obtain ⟨P, t', s', hP, hts⟩ := exists_hasGoodReduction_comp_eq_prod O t s hA Finset.univ
  refine hasGoodReduction_of_comp_eq_pow O t' s' hN ?_ hP
  have := congrArg AbelianVariety.End.toHom h
  rw [AbelianVariety.End.toHom_sum, AbelianVariety.End.toHom_natCast] at this
  rw [hts, ← this]
  rfl

end SectionConjecture.Standard
