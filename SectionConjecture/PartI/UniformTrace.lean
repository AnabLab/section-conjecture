import Mathlib.RingTheory.Norm.Transitivity
import SectionConjecture.PartI.DifferentTower
import SectionConjecture.PartI.FrobeniusBound
import SectionConjecture.AbelianVarieties.PointTrace
import SectionConjecture.Foundations.AbVarProduct

/-!
# Uniform divisibility of the group trace

Lemma 4.1 (`splitlocal.tex`, lines 193–202) uses the proof of Lemma 2.2 over a field of
good reduction for a family of varying dimension. We state the group estimate over that
field and transport it to points of a variety defined over a smaller field.
-/

noncomputable section

namespace SectionConjecture.PartI

open CpExt

variable (p : ℕ) [Fact p.Prime]

/-- For a finite extension `E/ℚ_[p]` embedded in `ℂ_[p]`, the absolute ramification index
is at most `e` if every element of the maximal ideal has norm to the power `e` at most
`‖p‖`. Indeed, the least positive valuation with `v(p) = 1` is the reciprocal of the
absolute ramification index. We assume `0 < e` separately. -/
def AbsoluteRamificationIndexLE (E : Type) [Field E] [Algebra E ℂ_[p]] (e : ℕ) : Prop :=
  ∀ x : E, ‖algebraMap E ℂ_[p] x‖ < 1 → ‖algebraMap E ℂ_[p] x‖ ^ e ≤ ‖(p : ℚ_[p])‖

/-- For the fixed field of good reduction in Lemma 4.1 (`splitlocal.tex`, lines 193–202),
the absolute degree bounds the ramification index of `intnorms.tex`, lines 74–86.
The field norm sends every element of the maximal ideal into `p ℤ_[p]`. -/
theorem absoluteRamificationIndexLE_finrank (E : Type) [Field E] [Algebra ℚ_[p] E]
    [FiniteDimensional ℚ_[p] E] [Algebra E ℂ_[p]] [IsScalarTower ℚ_[p] E ℂ_[p]] :
    AbsoluteRamificationIndexLE p E (Module.finrank ℚ_[p] E) := by
  intro x hx
  have hnorm : ‖Algebra.norm ℚ_[p] x‖ = ‖algebraMap E ℂ_[p] x‖ ^ Module.finrank ℚ_[p] E := by
    rw [← norm_algebraMap' ℂ_[p], Algebra.norm_eq_prod_embeddings, norm_prod]
    simp only [norm_algHom_eq _ (IsScalarTower.toAlgHom ℚ_[p] E ℂ_[p]) x,
      IsScalarTower.toAlgHom_apply, Finset.prod_const, Finset.card_univ, AlgHom.card]
  rw [← hnorm, Padic.norm_p, ← zpow_neg_one, Padic.norm_le_pow_iff_norm_lt_pow_add_one,
    neg_add_cancel, zpow_zero, hnorm]
  exact pow_lt_one₀ (norm_nonneg _) hx Module.finrank_pos.ne'

variable {D e : ℕ}

/-- The group trace in Lemma 2.2 (`intnorms.tex`, lines 74–199), uniformly as in Lemma 4.1
(`splitlocal.tex`, lines 87–98 and 179–203, `eq:splittrace`). The constant depends only on
`p`, the Frobenius exponent `D` and the bound `e` on absolute ramification.

The kernel criterion gives a factorization of `[p^(D-1)]` through `F^D`. Thus `V^D` is
divisible by `[p]` and duality gives `p`-rank zero. A prime-to-`p` multiple of the point
then lies in the formal group. In integral formal parameters of each model, iterating the
factorization gives `eq:multival`. This and `eq:tracepower` use only the ramification bound
and `D` for fixed `p`. The minimum valuation bounds sums from below in every dimension.
The one-variable formal sum recovers the depth of the group trace without losing torsion.
For odd `p`, the formal logarithm and exponential on `p O_E` give exact division by `p^m`
at depth `m + 1`, and Bézout removes the prime-to-`p` multiplier.

This result needs further decomposition. -/
theorem uniform_good_trace (hp : p ≠ 2) (hD : 2 ≤ D) (he : 0 < e) :
    ∃ C : ℝ, ∀ (E : Type) [Field E] [Algebra ℚ_[p] E] [FiniteDimensional ℚ_[p] E]
      [Algebra E ℂ_[p]] [IsScalarTower ℚ_[p] E ℂ_[p]], AbsoluteRamificationIndexLE p E e →
      ∀ (A : SAV.AbVar E) (𝒜 : A.GoodModel (placeSubring p (algebraMap E ℂ_[p]))),
        𝒜.FrobeniusBound p D →
        ∀ (m : ℕ) (M : IntermediateField E ℂ_[p]) [FiniteDimensional E M],
          D * (m + C) ≤ different p E M → ∀ P : A.Point M,
            ∃ Q : A.Point E, pointTrace p A M P = A.map (Algebra.ofId E ℂ_[p]) ((p ^ m) • Q) := by
  sorry

/-- The trace over `E` on the underlying points of `B/k`. This is the contribution of one
orbit in the descent of Lemma 2.2 (`intnorms.tex`, lines 200–217), with the same constant
for all `B` as required in Lemma 4.1 (`splitlocal.tex`, lines 193–202). -/
theorem uniform_good_trace_baseChange (hp : p ≠ 2) (hD : 2 ≤ D)
    {k : Type} [Field k] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [Algebra k ℂ_[p]] [IsScalarTower ℚ_[p] k ℂ_[p]]
    (E : IntermediateField k ℂ_[p]) [FiniteDimensional k E] :
    ∃ C : ℝ, ∀ (B : SAV.AbVar k) (𝒜 : (B.baseChange E).GoodModel (intSubring p E)),
      𝒜.FrobeniusBound p D →
      ∀ (m : ℕ) (M : IntermediateField E ℂ_[p]) [FiniteDimensional E M],
        D * (m + C) ≤ different p E M → ∀ P : B.Point M, ∃ Q : B.Point E,
          (∑ τ : M →ₐ[E] ℂ_[p], B.map (τ.restrictScalars k) P) = B.map E.val ((p ^ m) • Q) := by
  have : FiniteDimensional ℚ_[p] E := Module.Finite.trans k E
  have : IsScalarTower ℚ_[p] E ℂ_[p] := IsScalarTower.to₁₃₄ ℚ_[p] k E ℂ_[p]
  obtain ⟨C, hC⟩ := uniform_good_trace p hp hD (Module.finrank_pos (R := ℚ_[p]) (M := E))
  refine ⟨C, ?_⟩
  intro B 𝒜 h𝒜 m M _ hm P
  obtain ⟨Q, hQ⟩ := hC E (absoluteRamificationIndexLE_finrank p E) (B.baseChange E) 𝒜 h𝒜 m M hm
    ((AV.baseChangePointEquiv (k := E) B M).symm P)
  refine ⟨AV.baseChangePointEquiv (k := E) B E Q, ?_⟩
  rw [pointTrace, finsum_eq_sum_of_fintype, AddMonoidHom.finsetSum_apply] at hQ
  have h := congrArg (AV.baseChangePointEquiv (k := E) B ℂ_[p]) hQ
  have hval : (Algebra.ofId E ℂ_[p]).restrictScalars k = E.val := rfl
  rw [map_sum, AV.baseChangePointEquiv_map, hval, map_nsmul] at h
  simpa only [AV.baseChangePointEquiv_map, AddEquiv.apply_symm_apply] using h

end SectionConjecture.PartI
