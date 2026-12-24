import SectionConjecture.AbelianVarieties.GoodReduction
import SectionConjecture.Foundations.AbVarBridge
import TauCeti.AlgebraicGeometry.AbelianVariety.End.Basic

/-!
# Good reduction passes to isogeny factors (S2 of Lemma 4.1, #871)

Standard result S2 of the plan for Lemma 4.1 (`lem:splitgood`, #716 and #868): over a discrete
valuation ring, if `Σ_i s_i t_i = [N]` on `B` with `N ≠ 0`, for homomorphisms `t_i : B → A_i`
and `s_i : A_i → B`, and every `A_i` has good reduction, then so does `B`. The homomorphisms
extend to the good models by `GoodModel.existsUnique_isExtension`.

Searched Mathlib, TauCeti and openai/math for the Néron–Ogg–Shafarevich criterion or for good
reduction of isogeny factors: none has them. openai/math has the Néron extension property for
abelian schemes over a DVR (`AbelianScheme.HomExtension`), and Néron models over global function
fields behind specification classes (`FunctionFieldBSD.NeronModels`), which do not apply here.
-/

namespace SectionConjecture.Standard

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry

variable {k : Type} [Field k]

/-- **Standard result.** (S2 of Lemma 4.1.) Let `O ⊆ k` be a discrete valuation ring with
fraction field `k`, `B` and `A_i` (`i` in a finite set) abelian varieties over `k`, and
`t_i : B → A_i`, `s_i : A_i → B` homomorphisms with `Σ_i s_i ∘ t_i = [N]` on `B` for some
`N > 0`. If every `A_i` has good reduction over `O`, then so does `B`.

Proof in the literature. Fix a prime `ℓ` different from the residue characteristic. The map
`(t_i) : T_ℓ B → ⊕_i T_ℓ A_i` is injective, since composing it with `Σ s_i` gives
multiplication by `N` on the torsion-free `T_ℓ B`, and it commutes with the Galois action. By
the Néron–Ogg–Shafarevich criterion inertia acts trivially on every `T_ℓ A_i`, hence on
`T_ℓ B`, so `B` has good reduction by the same criterion: J.-P. Serre, J. Tate, *Good reduction
of abelian varieties*, Ann. of Math. 88 (1968), §1, Theorem 1 and Corollary 2; S. Bosch,
W. Lütkebohmert, M. Raynaud, *Néron Models*, Springer, 1990, §7.4, Theorem 5. Its Néron model
is then an abelian scheme, a good model in the sense of `SAV.AbVar.GoodModel` (BLR §1.2,
Proposition 8). -/
theorem hasGoodReduction_of_sum_comp_eq (O : ValuationSubring k) [IsDiscreteValuationRing O]
    {B : AbelianVariety k} {ι : Type} [Fintype ι] {A : ι → AbelianVariety k}
    (t : ∀ i, B ⟶ A i) (s : ∀ i, A i ⟶ B) {N : ℕ} (hN : 0 < N)
    (h : ∑ i, AbelianVariety.End.ofHom (t i ≫ s i) = (N : AbelianVariety.End B))
    (hA : ∀ i, (ofTC (A i)).HasGoodReduction O) :
    (ofTC B).HasGoodReduction O := by
  sorry

end SectionConjecture.Standard
