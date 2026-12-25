import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.Trace.Defs
import SectionConjecture.Foundations.CoeffBounds
import SectionConjecture.Foundations.CpExtensions
import SectionConjecture.PartI.DifferentTrace
import SectionConjecture.PartI.TracePowerSums

/-!
# Three estimates for the trace of a formal point

The proof of Lemma 2.2 (`lem:large`, `intnorms.tex`, lines 103–198) bounds the trace of a
formal point through three elementary estimates. They are the parts of
`PartI.uniform_formal_trace` (#1654) that need neither formal groups nor good models.
Valuations are written as norms in `ℂ_p`: `v_p(y) ≥ a` reads `‖y‖ ≤ p^(-a)`.

* `norm_trace_le_of_different` (`eq:diffmet`, lines 74–86): the different gives a lower bound
  for the valuation of traces.
* `exists_norm_trace_pow_le` (`eq:tracepower`, lines 149–158): traces of `p^t`-th powers of
  elements of the maximal ideal are divisible by `p^t` up to a constant. The constant depends
  only on `p` and a bound for the absolute ramification index.
* `norm_coeff_le_of_norm_coeff_subst_le` (lines 174–198): a power series `S(T)` without
  constant term is as small as `ℓ(S(T))`, when `ℓ` looks like a formal logarithm.

The first two give `v_p(Tr_{M/E}(w^I)) ≥ max(t(I), ∂(M/E)) - C₂` (lines 160–172). The third
recovers the coordinates of the group trace from their logarithm without losing torsion.
-/

noncomputable section

namespace SectionConjecture.PartI

open CpExt

variable (p : ℕ) [Fact p.Prime]

/-- **Traces and the different** (`eq:diffmet`, `intnorms.tex`, lines 74–86):
`v_p(Tr_{M/E} x) ≥ v_p(x) + ∂(M/E) - 1`. The manuscript has `1/e_E` in place of `1`; the
weaker bound suffices for Lemma 2.2, since this term only enters its constants.

Proof in the manuscript: divide `x` by a power `π^k` of a uniformizer of `E`, with `v_p(π^k)`
just below `v_p(x) + ∂(M/E)`. The quotient has valuation at least `-∂(M/E)`, so it lies in the
inverse different (J.-P. Serre, *Local Fields*, Chapter III), and its trace is integral.

Proof: from `CpExt.norm_mul_norm_trace_le` and `CpExt.rpow_different_le_of_norm_le`. -/
theorem norm_trace_le_of_different {E : Type} [Field E] [Algebra ℚ_[p] E]
    [FiniteDimensional ℚ_[p] E] [Algebra E ℂ_[p]] [IsScalarTower ℚ_[p] E ℂ_[p]]
    (M : IntermediateField E ℂ_[p]) [FiniteDimensional E M] (x : M) :
    ‖algebraMap E ℂ_[p] (Algebra.trace E M x)‖ ≤
      (p : ℝ) ^ (1 - different p E M) * ‖(x : ℂ_[p])‖ := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rcases eq_or_ne (Algebra.trace E M x) 0 with h0 | h0
  · rw [h0, map_zero, norm_zero]
    positivity
  have ht : 0 < ‖algebraMap E ℂ_[p] (Algebra.trace E M x)‖ :=
    norm_pos_iff.2 ((map_ne_zero _).2 h0)
  -- `p^∂(M/E) ≤ p ‖x‖ / ‖Tr x‖`, since each `z` in the inverse different has
  -- `‖z‖ ‖Tr x‖ ≤ p ‖x‖`.
  have hd := rpow_different_le_of_norm_le p M fun z hz ↦
    (le_div_iff₀ ht).2 (norm_mul_norm_trace_le p M hz x)
  rw [Real.rpow_sub hp0, Real.rpow_one, div_mul_eq_mul_div,
    le_div_iff₀ (Real.rpow_pos_of_pos hp0 _), mul_comm]
  exact (le_div_iff₀ ht).1 hd

/-- **Traces of powers** (`eq:tracepower`, `intnorms.tex`, lines 149–158). There is `C`,
depending only on `p` and the bound `e` on the absolute ramification index of `E`, such that
`v_p(Tr_{M/E}(w^j)) ≥ v_p(j) - C` for every `w` in the maximal ideal of `M` and `j ≥ 1`. The
hypothesis on `E` is `AbsoluteRamificationIndexLE p E e` from `UniformTrace.lean`, written
out: every element of the maximal ideal of `E` has valuation at least `1/e`.

Proof in the manuscript: the polynomial `∏_τ (1 - τ(w) T)`, over the `E`-embeddings `τ` of
`M`, has constant coefficient one and all other coefficients in the maximal ideal of `E`.
So its negative logarithm `∑_j Tr_{M/E}(w^j) T^j / j` has coefficients of valuation at least
`inf_{l ≥ 1} (l/e - v_p(l)) > -∞`.

Proof: from `norm_algebraMap_trace_pow_le`. -/
theorem exists_norm_trace_pow_le {e : ℕ} (he : 0 < e) :
    ∃ C : ℝ, ∀ (E : Type) [Field E] [Algebra ℚ_[p] E] [FiniteDimensional ℚ_[p] E]
      [Algebra E ℂ_[p]] [IsScalarTower ℚ_[p] E ℂ_[p]],
      (∀ x : E, ‖algebraMap E ℂ_[p] x‖ < 1 → ‖algebraMap E ℂ_[p] x‖ ^ e ≤ ‖(p : ℚ_[p])‖) →
      ∀ (M : IntermediateField E ℂ_[p]) [FiniteDimensional E M] (w : M),
        ‖(w : ℂ_[p])‖ < 1 → ∀ j : ℕ, 0 < j →
          ‖algebraMap E ℂ_[p] (Algebra.trace E M (w ^ j))‖ ≤ (p : ℝ) ^ C * ‖(j : ℚ_[p])‖ :=
  ⟨e, fun _ _ _ _ _ _ hE M _ w hw _ hj ↦ norm_algebraMap_trace_pow_le p he hE M w hw hj⟩

/-- **The degree induction** (`intnorms.tex`, lines 174–198). Let `ℓ = ∑ c_I X^I` be a
`g`-tuple of power series over `ℂ_p` in `g` variables, with linear part `X` and
`v_p(c_I) ≥ -v_p(|I|)`, like the logarithm of an integral formal group law. Let `S(T)` be a
`g`-tuple of power series without constant term. If every coefficient of `ℓ(S(T))` has valuation
at least `r ≥ 1`, then so does every coefficient of `S(T)`.

Proof in the manuscript: induction on the degree `n`. The coefficient of `T^n` in `ℓ_k(S(T))` is
that of `S_k` plus, for `|I| ≥ 2`, `c_I` times sums of products of `|I|` coefficients of `S` of
degree less than `n`. These terms have valuation at least `|I| r - v_p(|I|) ≥ r`.

Proof: by induction on the degree. -/
theorem norm_coeff_le_of_norm_coeff_subst_le {g : ℕ} (ℓ : Fin g → MvPowerSeries (Fin g) ℂ_[p])
    (hℓ₁ : ∀ k i, MvPowerSeries.coeff (Finsupp.single i 1) (ℓ k) = if i = k then 1 else 0)
    (hℓ : ∀ k (I : Fin g →₀ ℕ), ‖(I.degree : ℂ_[p]) * MvPowerSeries.coeff I (ℓ k)‖ ≤ 1)
    (S : Fin g → PowerSeries ℂ_[p]) (hS : ∀ i, PowerSeries.constantCoeff (S i) = 0)
    {r : ℝ} (hr : 1 ≤ r)
    (h : ∀ k n, ‖PowerSeries.coeff n (MvPowerSeries.subst S (ℓ k))‖ ≤ (p : ℝ) ^ (-r))
    (i : Fin g) (n : ℕ) : ‖PowerSeries.coeff n (S i)‖ ≤ (p : ℝ) ^ (-r) := by
  classical
  have hε : 0 ≤ (p : ℝ) ^ (-r) := by positivity
  have ha : MvPowerSeries.HasSubst S := MvPowerSeries.hasSubst_of_constantCoeff_zero hS
  induction n using Nat.strong_induction_on generalizing i with
  | _ n ih =>
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hS i, norm_zero]
    exact hε
  -- The coefficient of `T^n` in `ℓ_i(S)` is the finite sum of the `t d` over the exponents `d`.
  have hfin := MvPowerSeries.coeff_subst_finite ha (ℓ i) (Finsupp.single () n)
  have hsum := MvPowerSeries.coeff_subst ha (ℓ i) (Finsupp.single () n)
  set t : (Fin g →₀ ℕ) → ℂ_[p] := fun d ↦ MvPowerSeries.coeff d (ℓ i) •
    MvPowerSeries.coeff (Finsupp.single () n) (d.prod fun s e ↦ S s ^ e)
  have hti : t (Finsupp.single i 1) = PowerSeries.coeff n (S i) := by
    simp only [t]
    rw [Finsupp.prod_single_index (h := fun s e ↦ S s ^ e) (pow_zero _), pow_one, hℓ₁,
      ite_eq_left rfl, one_smul]
    rfl
  -- Every other term is small: it vanishes in degree at most one, and otherwise a product of
  -- `|d| ≥ 2` coefficients of `S` of degree less than `n` controls it.
  have ht₁ : ∀ d ≠ Finsupp.single i 1, ‖t d‖ ≤ (p : ℝ) ^ (-r) := by
    intro d hd
    rcases lt_or_ge 1 d.degree with h2 | hle
    · have hprod : ‖PowerSeries.coeff n (d.prod fun s e ↦ S s ^ e)‖ ≤
          ((p : ℝ) ^ (-r)) ^ d.degree :=
        norm_coeff_prod_le hε d.support (fun s ↦ S s ^ d s) d
          (fun s _ ↦ pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr (hS s)) _)
          (fun s _ k hk ↦ norm_coeff_pow_le hε (hS s) (fun k hk ↦ ih k hk s) (d s) hk)
          (by rw [Finsupp.degree_apply] at h2; omega)
      calc ‖t d‖ = ‖MvPowerSeries.coeff d (ℓ i)‖ *
            ‖PowerSeries.coeff n (d.prod fun s e ↦ S s ^ e)‖ := by
            simp [t, norm_mul]
        _ ≤ ‖MvPowerSeries.coeff d (ℓ i)‖ * ((p : ℝ) ^ (-r)) ^ d.degree := by gcongr
        _ ≤ (p : ℝ) ^ (-r) :=
          CpExt.norm_mul_pow_le_of_norm_natCast_mul_le p (by omega) (hℓ i d) hr
    · suffices t d = 0 by rw [this, norm_zero]; exact hε
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
      · rw [Finsupp.degree_eq_zero_iff] at h0
        subst h0
        simp [t, hn.ne']
      · obtain ⟨j, rfl⟩ := exists_eq_single_of_degree_eq_one h1
        have hji : j ≠ i := fun hji ↦ hd (hji ▸ rfl)
        simp [t, hℓ₁, hji]
  rw [finsum_eq_sum_of_support_subset t (s := insert (Finsupp.single i 1) hfin.toFinset)
    fun d hd ↦ Finset.mem_insert_of_mem (hfin.mem_toFinset.mpr hd),
    ← Finset.add_sum_erase _ _ (Finset.mem_insert_self _ _), hti] at hsum
  rw [eq_add_neg_of_add_eq hsum.symm]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h i n) ?_)
  rw [norm_neg]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hε
    fun d hd ↦ ht₁ d (Finset.ne_of_mem_erase hd)

end SectionConjecture.PartI
