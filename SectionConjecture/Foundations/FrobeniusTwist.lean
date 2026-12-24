import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Minpoly.Field

/-!
# Untwisting `u^{p^m} = P(t)` in characteristic `p`

Let `M` be a field of characteristic `p` containing a perfect field `k`, and let `P ∈ k[X]` have
degree `d` with `1 ≤ d < p`. For `P^{(p^{-m})}` the polynomial whose coefficients are the
`p^m`-th roots of those of `P`, `P^{(p^{-m})}(σ)^{p^m} = P(σ^{p^m})` (`aeval_map_symm_pow`).

* `exists_pow_eq_of_pow_eq_aeval`: if `u^{p^m} = P(t)` for `t, u ∈ M`, then `t = σ^{p^m}` for some
  `σ ∈ M` with `u = P^{(p^{-m})}(σ)`.

So a field `M = k(t, ϑ)` with `e (ϑ^p − ϑ)^{p^m} = P(t)` is the Artin–Schreier field
`k(σ, ϑ)`, `ϑ^p − ϑ = (P/e)^{(p^{-m})}(σ)`: the residue fields of draft §3 (`metrodisks.tex`
l.174–200, eq:asredmetro) are Frobenius twists of Artin–Schreier curves.

Proof: let `σ'` be a `p^m`-th root of `t` in an algebraic closure of `M`. Then
`P^{(p^{-m})}(σ')^{p^m} = P(t) = u^{p^m}`, so `P^{(p^{-m})}(σ') = u`. The minimal polynomial of `σ'`
over `M` divides `X^{p^m} − t = (X − σ')^{p^m}`, so it is `(X − σ')^r`, and it divides
`P^{(p^{-m})} − u`, so `1 ≤ r ≤ d < p`. Its coefficient `−r σ'` of `X^{r−1}` lies in `M`, and `r`
is invertible in `M`, so `σ' ∈ M`.
-/

noncomputable section

open Polynomial

namespace SectionConjecture.FrobeniusTwist

variable {p : ℕ} [hp : Fact p.Prime] {k : Type*} [Field k] [CharP k p] [PerfectRing k p]

/-- `x ↦ x^{p^m}` is injective on a reduced ring of characteristic `p`. -/
theorem eq_of_pow_eq_pow {R : Type*} [CommRing R] [IsReduced R] [CharP R p] (m : ℕ) {x y : R}
    (h : x ^ p ^ m = y ^ p ^ m) : x = y := by
  have h' : (x - y) ^ p ^ m = 0 := by rw [sub_pow_char_pow, h, sub_self]
  exact sub_eq_zero.mp (IsNilpotent.eq_zero ⟨_, h'⟩)

/-- **`P^{(p^{-m})}(σ)^{p^m} = P(σ^{p^m})`**, where `P^{(p^{-m})}` takes the `p^m`-th roots of the
coefficients of `P`. -/
theorem aeval_map_symm_pow {M : Type*} [Field M] [Algebra k M] (m : ℕ) (P : k[X]) (σ : M) :
    aeval σ (P.map (iterateFrobeniusEquiv k p m).symm.toRingHom) ^ p ^ m =
      aeval (σ ^ p ^ m) P := by
  have : CharP M p := charP_of_injective_algebraMap (algebraMap k M).injective p
  have hcomp : (iterateFrobenius M p m).comp (algebraMap k M) =
      (algebraMap k M).comp (iterateFrobenius k p m) := by
    ext x
    simp [iterateFrobenius_def]
  have hP : (P.map (iterateFrobeniusEquiv k p m).symm.toRingHom).map (iterateFrobenius k p m) =
      P := by
    rw [Polynomial.map_map]
    conv_rhs => rw [← Polynomial.map_id (p := P)]
    congr 1
    ext x
    simp only [RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe,
      RingEquiv.coe_toRingHom, RingHom.id_apply, ← coe_iterateFrobeniusEquiv,
      RingEquiv.apply_symm_apply]
  rw [← iterateFrobenius_def (R := M) p m, aeval_def, hom_eval₂, hcomp, ← eval₂_map, hP,
    iterateFrobenius_def, ← aeval_def]

/-- **Untwisting** (see the module docstring). Let `M ⊇ k` be fields, `k` perfect of
characteristic `p`, and `P ∈ k[X]` with `1 ≤ deg P < p`. If `u^{p^m} = P(t)` for `t, u ∈ M`, then
`t = σ^{p^m}` for some `σ ∈ M` with `u = P^{(p^{-m})}(σ)`. -/
theorem exists_pow_eq_of_pow_eq_aeval {M : Type*} [Field M] [Algebra k M] (m : ℕ) {t u : M}
    {P : k[X]} (hd1 : 1 ≤ P.natDegree) (hdp : P.natDegree < p) (h : u ^ p ^ m = aeval t P) :
    ∃ σ : M, σ ^ p ^ m = t ∧
      u = aeval σ (P.map (iterateFrobeniusEquiv k p m).symm.toRingHom) := by
  classical
  have : CharP M p := charP_of_injective_algebraMap (algebraMap k M).injective p
  set P' := P.map (iterateFrobeniusEquiv k p m).symm.toRingHom with hP'
  have hq : 0 < p ^ m := pow_pos hp.out.pos m
  let Ω := AlgebraicClosure M
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap M Ω).injective p
  obtain ⟨σ', hσ'⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap M Ω t) hq
  -- `P'(σ') = u`
  have hu : aeval σ' P' = algebraMap M Ω u := by
    refine eq_of_pow_eq_pow (p := p) m ?_
    rw [aeval_map_symm_pow, hσ', aeval_algebraMap_apply, ← h, map_pow]
  -- the minimal polynomial of `σ'` over `M` is `(X - σ')^r`
  have hroot : aeval σ' (X ^ p ^ m - C t) = 0 := by
    rw [map_sub, map_pow, aeval_X, aeval_C, hσ', sub_self]
  have hint : IsIntegral M σ' :=
    ⟨X ^ p ^ m - C t, monic_X_pow_sub_C t hq.ne', by rwa [← aeval_def]⟩
  set μ := minpoly M σ' with hμ
  have hμmon : μ.Monic := minpoly.monic hint
  have hdvd : μ.map (algebraMap M Ω) ∣ (X - C σ') ^ p ^ m := by
    have h1 : (X ^ p ^ m - C t).map (algebraMap M Ω) = (X - C σ') ^ p ^ m := by
      rw [sub_pow_char_pow, ← C_pow, hσ', Polynomial.map_sub, Polynomial.map_pow, map_X, map_C]
    rw [← h1]
    exact Polynomial.map_dvd _ (minpoly.dvd M σ' hroot)
  obtain ⟨r, -, hassoc⟩ := (dvd_prime_pow (prime_X_sub_C σ') _).mp hdvd
  have hμeq : μ.map (algebraMap M Ω) = (X - C σ') ^ r :=
    eq_of_monic_of_associated (hμmon.map _) ((monic_X_sub_C σ').pow r) hassoc
  have hrdeg : μ.natDegree = r := by
    have := congrArg natDegree hμeq
    rwa [hμmon.natDegree_map, natDegree_pow, natDegree_X_sub_C, mul_one] at this
  -- `1 ≤ r ≤ deg P < p`
  have hr0 : 0 < r := hrdeg ▸ minpoly.natDegree_pos hint
  have hrp : r < p := by
    have hdeg : (P'.map (algebraMap k M) - C u).natDegree = P.natDegree := by
      rw [natDegree_sub_C, natDegree_map_eq_of_injective (algebraMap k M).injective,
        hP', natDegree_map_eq_of_injective (iterateFrobeniusEquiv k p m).symm.injective]
    have hne : P'.map (algebraMap k M) - C u ≠ 0 := fun h0 ↦ by
      rw [h0, natDegree_zero] at hdeg
      omega
    have hroot' : aeval σ' (P'.map (algebraMap k M) - C u) = 0 := by
      rw [map_sub, aeval_map_algebraMap, hu, aeval_C, sub_self]
    have := natDegree_le_of_dvd (minpoly.dvd M σ' hroot') hne
    rw [← hμ, hrdeg, hdeg] at this
    omega
  -- `σ' ∈ M`, by the coefficient of `X^{r-1}`
  have hnext : algebraMap M Ω μ.nextCoeff = -((r : Ω) * σ') := by
    rw [← nextCoeff_map (algebraMap M Ω).injective, hμeq, (monic_X_sub_C σ').nextCoeff_pow,
      nextCoeff_X_sub_C, nsmul_eq_mul, mul_neg]
  have hrM : (r : M) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff M p]
    exact fun hd ↦ absurd (Nat.le_of_dvd hr0 hd) (not_le.mpr hrp)
  have hrΩ : (r : Ω) ≠ 0 := by
    rw [← map_natCast (algebraMap M Ω)]
    exact (_root_.map_ne_zero _).mpr hrM
  have hσ : algebraMap M Ω (-μ.nextCoeff / r) = σ' := by
    rw [map_div₀, map_neg, hnext, map_natCast, neg_neg, mul_div_cancel_left₀ _ hrΩ]
  refine ⟨-μ.nextCoeff / r, (algebraMap M Ω).injective ?_, (algebraMap M Ω).injective ?_⟩
  · rw [map_pow, hσ, hσ']
  · rw [← aeval_algebraMap_apply, hσ, hu]

end SectionConjecture.FrobeniusTwist
