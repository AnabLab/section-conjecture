import SectionConjecture.AbelianVarieties.GoodReduction
import SectionConjecture.Foundations.AbelJacobiSystem
import SectionConjecture.Foundations.AbVarBridge
import SectionConjecture.Foundations.CurveJacobian
import SectionConjecture.Curves.Places
import Mathlib.NumberTheory.PrimeCounting

/-!
# The choice of `p` in §5

Work item B10 of the Theorem 5.1 list (#557, #592). Section 5 of the draft (`splitglobal.tex`
l.21–28) fixes a prime `p` with these properties:
* `p > 2g`, `p ∉ S₀` and `p` splits completely in `K`;
* `X` has good reduction and the Jacobian has positive `p`-rank in reduction at every `v ∣ p`.

"Such primes contain a set of positive density" (l.29). The finite set `S₀` of residue
characteristics does not change densities, so `IsGoodPrime` leaves it out, and
`exists_isGoodPrime_gt` gives such primes outside any finite set.

The places over `p` are indexed by the embeddings `σ : K →+* ℂ_p`, as in `PartI/Defect.lean`, with
valuation subrings `placeSubring p σ`. The prime `p` splits completely in `K` exactly when every
such embedding lands in `ℚ_p`. Indeed the closure of `σ(K)` is the completion `K_v`, and `K_v = ℚ_p`
means `e_v = f_v = 1`.

The conditions are stated in the form of the hypotheses `hpg`, `hsplit`, `hgood` and `hrank` of
Theorem 5.1 (`metrotower`, #594). Good reduction and the `p`-rank of the reduction do not depend
on the model of `F` or on the Jacobian, so `IsGoodPrime` asks for them for every model `X`
(given by its generic point, as in `CoverTower`) and every coherent Abel–Jacobi system of `X`.
-/

open AlgebraicGeometry CategoryTheory Filter

namespace SectionConjecture.Standard

/-- **The conditions on `p` in §5** (`splitglobal.tex` l.24–28), apart from `p ∉ S₀`:
* `p > 2g`;
* `p` splits completely in `K`, that is, every embedding `K → ℂ_p` lands in `ℚ_p`;
* at the place of every such embedding, the curve has good reduction and its Jacobian has
  positive `p`-rank in reduction.

The last condition is asked of every model `X` of `F`, given by its generic point
`Spec F → X`, and every coherent Abel–Jacobi system `𝒥X` of `X`, with Jacobian `𝒥X.J`. -/
def IsGoodPrime (K F : Type) [Field K] [Field F] [Algebra K F] (p : ℕ) [Fact p.Prime] : Prop :=
  2 * genus K F < p ∧
    (∀ σ : K →+* ℂ_[p], Set.range σ ⊆ Set.range (algebraMap ℚ_[p] ℂ_[p])) ∧
    ∀ (X : SmoothProjCurve K) (ηX : SAV.spec K F ⟶ X.toOver), Flat ηX.left → Mono ηX.left →
      ∀ (𝒥X : X.AbelJacobiSystem) (σ : K →+* ℂ_[p]),
        X.HasGoodReduction (placeSubring p σ) ∧
          0 < (ofTC 𝒥X.J).reductionPRank (placeSubring p σ) p

variable {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F]

/-- **The primes of §5 have positive lower density** (`splitglobal.tex` l.24–41). Among the
primes up to `N`, a proportion bounded below by a positive constant satisfies `IsGoodPrime`.

The draft's argument: choose an auxiliary prime `l ∤ 2g`, and let `M/ℚ` be a finite Galois
extension containing `K` and the field of definition of `J_X[l]`. By the Chebotarev density
theorem in its natural-density form (J.-P. Serre, *Abelian `l`-adic representations and elliptic
curves*, Ch. I, §2.2), the primes splitting completely in `M` have density `1 / [M : ℚ]`. Up to
finitely many exceptions, such a `p` is larger than `4g²`, `X` has good reduction at every
`v ∣ p`, and `K_v = ℚ_p`. Frobenius at `v` acts trivially on `J_X[l]`, so its trace `a_v` is `2g`
modulo `l`, hence nonzero. The Weil bound `|a_v| ≤ 2g √p < p` makes `a_v` nonzero modulo `p`. If
the `p`-rank were zero, every root of the characteristic polynomial of Frobenius would have
positive `p`-adic valuation, and `a_v` would be divisible by `p`.

This needs further decomposition. -/
theorem exists_pos_lowerDensity_isGoodPrime (hF : IsCurveFunctionField K F)
    (hg : 2 ≤ genus K F) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N in atTop,
      c * Nat.primeCounting N ≤
        {p : ℕ | p ≤ N ∧ ∃ hp : p.Prime, haveI := Fact.mk hp; IsGoodPrime K F p}.ncard := by
  sorry

/-- **Choosing `p` outside a finite set** (`splitglobal.tex` l.24–29): there are primes satisfying
`IsGoodPrime` beyond any bound, so outside any finite set `S₀`. -/
theorem exists_isGoodPrime_gt (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F) (N : ℕ) :
    ∃ p, N < p ∧ ∃ hp : p.Prime, haveI := Fact.mk hp; IsGoodPrime K F p := by
  obtain ⟨c, hc, hden⟩ := exists_pos_lowerDensity_isGoodPrime hF hg
  by_contra hcon
  have hgrow : Tendsto (fun M : ℕ ↦ c * (Nat.primeCounting M : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp Nat.tendsto_primeCounting).const_mul_atTop hc
  obtain ⟨M, hM, hbig⟩ := (hden.and (hgrow.eventually_gt_atTop ((N : ℝ) + 1))).exists
  have hsub : {p : ℕ | p ≤ M ∧ ∃ hp : p.Prime, haveI := Fact.mk hp; IsGoodPrime K F p} ⊆
      ↑(Finset.range (N + 1)) := fun p hp ↦ by
    by_contra hpN
    simp only [Finset.coe_range, Set.mem_Iio, not_lt] at hpN
    exact hcon ⟨p, by omega, hp.2⟩
  have hcard := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset, Finset.card_range] at hcard
  have : ((({p : ℕ | p ≤ M ∧ ∃ hp : p.Prime, haveI := Fact.mk hp; IsGoodPrime K F p}.ncard : ℕ) :
      ℝ)) ≤ N + 1 := by exact_mod_cast hcard
  linarith

end SectionConjecture.Standard
