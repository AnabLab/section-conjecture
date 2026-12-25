import SectionConjecture.AbelianVarieties.FormalCoordinates
import SectionConjecture.PartI.FrobeniusCongruence
import SectionConjecture.PartI.TraceCoordinates
import SectionConjecture.AbelianVarieties.PointTrace
import SectionConjecture.AbelianVarieties.ReductionMod
import SectionConjecture.PartI.FrobeniusBound
import SectionConjecture.PartI.TraceEstimates
import SectionConjecture.Foundations.MvCoeffBounds
import SectionConjecture.Foundations.MvFormalGroupDifference
import SectionConjecture.Foundations.MvFormalGroupSum
import SectionConjecture.Foundations.IntSubringDVR

/-!
# The trace of a formal point in formal coordinates

The steps of the proof of `PartI.uniform_formal_trace` (Lemma 2.2, `intnorms.tex`, lines
103–198, uniformly as in Lemma 4.1). Formal coordinates `χ` of the good model
(`nonempty_formalCoordinates`) turn the statement into one about the formal group law `χ.law`
over `O_E` and the series

  `S(T) = ∑^F_τ T τ(w) ∈ T ℂ_p[[T]]^g` (lines 174–181),

the formal sum, over the `E`-embeddings `τ : M → ℂ_p`, of `T` times the conjugates of the
coordinates `w` of the point (`traceSeries`).

* `FormalCoordinates.frobeniusCongruence` (lines 113–147): the Frobenius bound on the special
  fibre gives `MvFormalGroup.FrobeniusCongruence` for the law.
* `exists_norm_coeff_log_le` (`eq:multival`, lines 127–147): for any law over `O_E` with this
  congruence, the coefficients `c_I` of its logarithm satisfy
  `v_p(c_I) ≥ -(1 - 1/D) t(I) - C₁`.
* `exists_norm_coeff_traceSeries_le` (lines 127–198): for any commutative law over `O_E` with
  this congruence, every coefficient of `S(T)` has valuation at least `∂(M/E)/D - C`. The
  constant depends only on `p`, `D` and the ramification bound `e`. Proved from
  `eq:multival`, the three estimates of `TraceEstimates.lean` and the identity
  `ℓ(S(T)) = ∑_I c_I Tr_{M/E}(w^I) T^|I|` (`MvFormalGroup.coeff_subst_foldr_addVia`).
* `exists_coord_reductionMod_pointTrace_eq_zero` (lines 174–181): `S(1)` gives the coordinates of
  the group trace. So, if every coefficient of `S(T)` is divisible by `p^n`, the trace is zero
  modulo `p^n`.
-/

noncomputable section

namespace SectionConjecture.PartI

open CpExt

variable (p : ℕ) [Fact p.Prime]

/-- **The series `S(T)`** of Lemma 2.2 (`intnorms.tex`, lines 174–181): the formal sum, for the
law `F` over `O ⊆ E`, of the tuples `T τ(w)` over the `E`-embeddings `τ : M → ℂ_p`. The
coefficients of `F` are mapped to `ℂ_p` through `E`. -/
def traceSeries {E : Type} [Field E] [Algebra E ℂ_[p]] {O : ValuationSubring E} {g : ℕ}
    (F : MvFormalGroup O g) (M : IntermediateField E ℂ_[p]) [FiniteDimensional E M]
    (w : Fin g → M) : Fin g → PowerSeries ℂ_[p] :=
  ((Finset.univ : Finset (M →ₐ[E] ℂ_[p])).toList.map fun τ i =>
      PowerSeries.C (τ (w i)) * PowerSeries.X).foldr
    (F.addVia ((algebraMap E ℂ_[p]).comp (algebraMap O E))) 0

variable {E : Type} [Field E] [Algebra ℚ_[p] E] [FiniteDimensional ℚ_[p] E] [Algebra E ℂ_[p]]
  [IsScalarTower ℚ_[p] E ℂ_[p]] {A : SAV.AbVar E}

/-- **The Frobenius congruence** (Lemma 2.2, `intnorms.tex`, lines 113–147). If the special fibre
of `𝒜` satisfies the Frobenius bound with exponent `D`, then in formal coordinates
`[p^(r(D-1))]_F` is congruent modulo the maximal ideal of `O_E` to a series in the
`X_i^(p^(rD))`, for every `r ≥ 1`.

Proof sketch. Put `q = p^(rD)` and `m = r(D-1)`. Over `R = k̄[Y]/(Y_i^q)`, with `k̄` the
geometric residue field, the point with coordinates `Y` is killed by the Frobenius `F^(rD)`,
since its coordinates become `Y_i^q = 0`. `FrobeniusBound.iterate` gives `[p^m] Y = 0`, so
`[p^m]_F(Y) ≡ 0` modulo `(𝔪_E, Y_i^q)`. As `[p^m]_F` is a homomorphism, this gives
`[p^m]_F(X +_F Y) ≡ [p^m]_F(X)` modulo `(𝔪_E, Y_i^q)`. Over the residue field, a series `φ` with
this property lies in `k[[X_i^q]]`: the derivative in `Y` at `0` shows that all partial
derivatives of `φ` vanish, so `φ = φ₁(X^p)`, and `φ₁` has the same property for the twisted law
`F^(p)` and `q/p`. -/
theorem _root_.SAV.AbVar.GoodModel.FormalCoordinates.frobeniusCongruence {D : ℕ}
    {𝒜 : A.GoodModel (placeSubring p (algebraMap E ℂ_[p]))} (χ : 𝒜.FormalCoordinates)
    (h𝒜 : 𝒜.FrobeniusBound p D) : χ.law.FrobeniusCongruence p D := by
  have := charP_residueField_placeSubring p (algebraMap E ℂ_[p])
  exact χ.frobeniusCongruence_of_frobeniusBound p h𝒜

/-- **The logarithm under the Frobenius congruence** (`eq:multival`, Lemma 2.2, `intnorms.tex`,
lines 127–147). There is `C₁`, depending only on `p`, `D` and the bound `e` on the absolute
ramification index of `E`, with the following property. Let `F` be a formal group law over `O_E`
with the Frobenius congruence for `D`, and let `ℓ = ∑ c_I X^I` be a logarithm of `F` over `ℂ_p`
with `v_p(c_I) ≥ -v_p(|I|)`, as given by `MvFormalGroup.exists_isLogarithm`. Then
`v_p(c_I) ≥ -(1 - 1/D) v_p(I_i) - C₁` for every `i` with `I_i > 0`. For the `i` with the least
`v_p(I_i)`, this is the manuscript's bound with `t(I) = min_{I_i > 0} v_p(I_i)`. The hypothesis on
`E` is `AbsoluteRamificationIndexLE p E e` from `UniformTrace.lean`, written out.

Proof in the manuscript. Given `I` and `i`, take `r = 1 + ⌊v_p(I_i)/D⌋`, so that `p^(rD) ∤ I_i`.
Let `H = [p^(r(D-1))]_F(X)`, and let `H'` keep only the monomials of `H` in the `X_j^(p^(rD))`.
By the congruence, `H - H'` has coefficients in `𝔪_E`, and so does the formal difference
`Δ = H -_F H'`. Now `ℓ(H) = p^(r(D-1)) ℓ(X)`, the series `ℓ(H')` has zero coefficient at `I`, and
`ℓ(H) - ℓ(H') = ℓ(Δ)`. The coefficients of `ℓ(Δ) = ∑_J c_J Δ^J` have valuation at least
`inf_{j ≥ 1} (j/e - v_p(j)) > -∞`, by the bound `v_p(c_J) ≥ -v_p(|J|)`. So
`v_p(c_I) ≥ -r(D-1) - O(1) ≥ -(1 - 1/D) v_p(I_i) - O(1)`.

Proof: from `MvFormalGroup.FrobeniusCongruence.exists_natCast_mul_coeff_eq` and
`CpExt.norm_coeff_subst_le`. -/
theorem exists_norm_coeff_log_le {D e : ℕ} (hD : 2 ≤ D) (he : 0 < e) :
    ∃ C : ℝ, ∀ (E : Type) [Field E] [Algebra ℚ_[p] E] [FiniteDimensional ℚ_[p] E]
      [Algebra E ℂ_[p]] [IsScalarTower ℚ_[p] E ℂ_[p]],
      (∀ x : E, ‖algebraMap E ℂ_[p] x‖ < 1 → ‖algebraMap E ℂ_[p] x‖ ^ e ≤ ‖(p : ℚ_[p])‖) →
      ∀ (g : ℕ) (F : MvFormalGroup (placeSubring p (algebraMap E ℂ_[p])) g),
        F.FrobeniusCongruence p D → ∀ ℓ : Fin g → MvPowerSeries (Fin g) ℂ_[p],
        F.IsLogarithm ((algebraMap E ℂ_[p]).comp (algebraMap _ E)) ℓ →
        (∀ k (I : Fin g →₀ ℕ), ‖(I.degree : ℂ_[p]) * MvPowerSeries.coeff I (ℓ k)‖ ≤ 1) →
        ∀ k (I : Fin g →₀ ℕ) i, 0 < I i →
          ‖MvPowerSeries.coeff I (ℓ k)‖ ≤
            (p : ℝ) ^ ((1 - 1 / (D : ℝ)) * padicValNat p (I i) + C) := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp₀ : (0 : ℝ) < p := by linarith
  -- elements of `𝔪_E` have norm at most `ρ = p^(-1/e)`, and `ρ^j ≤ B ‖j‖` for `j ≥ 1`
  set ρ : ℝ := (p : ℝ)⁻¹ ^ ((e : ℝ)⁻¹) with hρ
  have hρ₀ : 0 ≤ ρ := by positivity
  have hρ₁ : ρ < 1 :=
    Real.rpow_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp) (by positivity)
  obtain ⟨B, hB₀, hB⟩ := CpExt.exists_pow_le_mul_norm_natCast p hρ₀ hρ₁
  refine ⟨Real.logb p B + ((D : ℝ) - 1), fun E _ _ _ _ _ hE g F hF ℓ hℓ hdeg k I i hi => ?_⟩
  set O := placeSubring p (algebraMap E ℂ_[p])
  set φ : O →+* ℂ_[p] := (algebraMap E ℂ_[p]).comp (algebraMap O E)
  have hm : ∀ x ∈ IsLocalRing.maximalIdeal O, ‖φ x‖ ≤ ρ := by
    intro x hx
    have hle : ‖φ x‖ ≤ 1 := CpExt.mem_padicComplexInt_iff.1 x.2
    have hlt : ‖φ x‖ < 1 := by
      refine lt_of_le_of_ne hle fun h1 => (IsLocalRing.mem_maximalIdeal x).1 hx ?_
      have hx₀ : (x : E) ≠ 0 := fun h₀ => by
        simp [φ, h₀] at h1
      have hinv : (x : E)⁻¹ ∈ O := by
        change algebraMap E ℂ_[p] (x : E)⁻¹ ∈ PadicComplexInt p
        rw [CpExt.mem_padicComplexInt_iff, map_inv₀, norm_inv]
        change ‖φ x‖⁻¹ ≤ 1
        rw [h1, inv_one]
      exact isUnit_iff_exists_inv.mpr ⟨⟨_, hinv⟩, Subtype.ext (mul_inv_cancel₀ hx₀)⟩
    have hpe := hE x hlt
    rw [Padic.norm_p] at hpe
    calc ‖φ x‖ = (‖φ x‖ ^ e) ^ ((e : ℝ)⁻¹) :=
          (Real.pow_rpow_inv_natCast (norm_nonneg _) he.ne').symm
      _ ≤ ρ := Real.rpow_le_rpow (by positivity) hpe (by positivity)
  -- `r = 1 + ⌊v_p(I_i)/D⌋`, so that `p^(rD) ∤ I_i`
  set v := padicValNat p (I i) with hv
  set r := 1 + v / D with hr
  have hD₀ : 0 < D := by omega
  have hI : ∃ i, ¬ p ^ (r * D) ∣ I i := by
    refine ⟨i, fun hdvd => pow_succ_padicValNat_not_dvd hi.ne' ((pow_dvd_pow p ?_).trans hdvd)⟩
    have := Nat.lt_div_mul_add (a := v) hD₀
    rw [hr, add_mul, one_mul]
    omega
  -- `p^(r(D-1)) c_I` is the coefficient of `X^I` in `ℓ(Δ)`, which is small
  obtain ⟨Δ, hΔ₀, hΔ, hΔℓ⟩ :=
    hF.exists_natCast_mul_coeff_eq (Fact.out : p.Prime).ne_zero (Nat.le_add_right 1 (v / D))
  have hbound := CpExt.norm_coeff_subst_le p (ℓ k) (hℓ.1 k) (hdeg k)
    (Δ := fun j => (Δ j).map φ) (fun j => by rw [MvPowerSeries.constantCoeff_map, hΔ₀, map_zero])
    (fun j J => by rw [MvPowerSeries.coeff_map]; exact hm _ (hΔ j J)) hB₀.le hB I
  rw [← hΔℓ ℂ_[p] φ ℓ hℓ k I hI, norm_mul, Nat.cast_pow, norm_pow, CpExt.norm_natCast_p,
    inv_pow, inv_mul_le_iff₀ (by positivity)] at hbound
  -- `r(D-1) ≤ (1 - 1/D) v + (D - 1)`
  have hrD : ((r * (D - 1) : ℕ) : ℝ) ≤ (1 - 1 / (D : ℝ)) * v + ((D : ℝ) - 1) := by
    have hD₁ : (1 : ℝ) ≤ D := by exact_mod_cast hD₀
    have hdiv : ((v / D : ℕ) : ℝ) ≤ (v : ℝ) / D := Nat.cast_div_le
    have hmul : ((v / D : ℕ) : ℝ) * ((D : ℝ) - 1) ≤ (v : ℝ) / D * ((D : ℝ) - 1) :=
      mul_le_mul_of_nonneg_right hdiv (by linarith)
    have hval : (v : ℝ) / D * ((D : ℝ) - 1) = (1 - 1 / (D : ℝ)) * v := by
      field_simp
    rw [hr, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ D), Nat.cast_add, Nat.cast_one]
    nlinarith
  calc ‖MvPowerSeries.coeff I (ℓ k)‖ ≤ (p : ℝ) ^ (r * (D - 1)) * B := hbound
    _ = (p : ℝ) ^ (((r * (D - 1) : ℕ) : ℝ) + Real.logb p B) := by
        rw [Real.rpow_add hp₀, Real.rpow_natCast, Real.rpow_logb hp₀ hp.ne' hB₀]
    _ ≤ (p : ℝ) ^ ((1 - 1 / (D : ℝ)) * v + (Real.logb p B + ((D : ℝ) - 1))) :=
        Real.rpow_le_rpow_of_exponent_le hp.le (by linarith)

/-- The elementary combination of the bounds for one term `c_I Tr_{M/E}(w^I)` in the proof of
`exists_norm_coeff_traceSeries_le` (Lemma 2.2, `intnorms.tex`, lines 160–172), with
`P = p`, `δ = ∂(M/E)` and `t = t(I)`: if `‖c_I‖ ≤ P^((1 - 1/D) t + C₁)`, and
`‖Tr_{M/E}(w^I)‖` is at most `P^(1 - δ)` and at most `P^C₂ P^(-t)`, then
`‖c_I Tr_{M/E}(w^I)‖ ≤ P^(-r)` as soon as `D (r + C₁ + max C₂ 0 + 1) ≤ δ`. -/
private theorem mul_le_of_bounds {P D t δ r C₁ C₂ a b : ℝ} (hP : 1 < P) (hD : 1 ≤ D)
    (hrδ : D * (r + (C₁ + max C₂ 0 + 1)) ≤ δ) (hb0 : 0 ≤ b)
    (ha : a ≤ P ^ ((1 - 1 / D) * t + C₁)) (hb₁ : b ≤ P ^ (1 - δ)) (hb₂ : b ≤ P ^ C₂ * P ^ (-t)) :
    a * b ≤ P ^ (-r) := by
  have hP0 : 0 < P := by linarith
  have hD0 : 0 < D := by linarith
  have hq : r + (C₁ + max C₂ 0 + 1) ≤ δ / D := (le_div_iff₀' hD0).2 hrδ
  have h1D : 0 ≤ 1 - 1 / D := by rw [sub_nonneg, div_le_one hD0]; exact hD
  have hδ : (1 - 1 / D) * δ = δ - δ / D := by ring
  have ht : (1 - 1 / D) * t = t - t / D := by ring
  rcases le_total t δ with htd | htd
  · calc a * b ≤ P ^ ((1 - 1 / D) * t + C₁) * P ^ (1 - δ) :=
          mul_le_mul ha hb₁ hb0 (by positivity)
      _ = P ^ ((1 - 1 / D) * t + C₁ + (1 - δ)) := (Real.rpow_add hP0 _ _).symm
      _ ≤ P ^ (-r) := Real.rpow_le_rpow_of_exponent_le hP.le
          (by linarith [mul_le_mul_of_nonneg_left htd h1D, le_max_right C₂ 0])
  · have : δ / D ≤ t / D := div_le_div_of_nonneg_right htd hD0.le
    calc a * b ≤ P ^ ((1 - 1 / D) * t + C₁) * (P ^ C₂ * P ^ (-t)) :=
          mul_le_mul ha hb₂ hb0 (by positivity)
      _ = P ^ ((1 - 1 / D) * t + C₁ + (C₂ + -t)) := by
          rw [Real.rpow_add hP0 ((1 - 1 / D) * t + C₁), Real.rpow_add hP0 C₂]
      _ ≤ P ^ (-r) := Real.rpow_le_rpow_of_exponent_le hP.le
          (by linarith [le_max_left C₂ 0])

/-- **The coefficients of `S(T)`** (Lemma 2.2, `intnorms.tex`, lines 127–198, uniformly as in
Lemma 4.1, `splitlocal.tex`, lines 193–202). There is `C`, depending only on `p`, `D` and the
bound `e` on the absolute ramification index of `E`, with the following property. Let `F` be a
commutative formal group law over `O_E` with the Frobenius congruence for `D`, and let `w` be
a tuple in the maximal ideal of a finite extension `M/E`. If `r ≥ 1` and `∂(M/E) ≥ D(r + C)`, then
every coefficient of `S(T)` has valuation at least `r`. The hypothesis on `E` is
`AbsoluteRamificationIndexLE p E e` from `UniformTrace.lean`, written out.

Proof, as in the manuscript. Let `ℓ = ∑ c_I X^I` be the logarithm of `F` over `ℂ_p`
(`MvFormalGroup.exists_isLogarithm`), with `v_p(c_I) ≥ -v_p(|I|)`. By
`MvFormalGroup.coeff_subst_foldr_addVia` and `Algebra.trace_eq_sum_embeddings`, the coefficient
of `T^n` in `ℓ(S(T))` is `∑_{|I| = n} c_I Tr_{M/E}(w^I)`. For `I ≠ 0` let `t = t(I)`, so that
`w^I = (w^(I/p^t))^(p^t)`. Then `v_p(c_I) ≥ -(1 - 1/D) t - C₁` (`exists_norm_coeff_log_le`),
`v_p(Tr_{M/E}(w^I)) ≥ ∂(M/E) - 1` (`norm_trace_le_of_different`) and
`v_p(Tr_{M/E}(w^I)) ≥ t - C₂` (`exists_norm_trace_pow_le`). Together, every term has valuation
at least `∂(M/E)/D - C₁ - max(C₂, 0) - 1 ≥ r`. The degree induction
`norm_coeff_le_of_norm_coeff_subst_le` transfers this bound to the coefficients of `S(T)`. None of
the constants depends on `g`. -/
theorem exists_norm_coeff_traceSeries_le {D e : ℕ} (hD : 2 ≤ D) (he : 0 < e) :
    ∃ C : ℝ, ∀ (E : Type) [Field E] [Algebra ℚ_[p] E] [FiniteDimensional ℚ_[p] E]
      [Algebra E ℂ_[p]] [IsScalarTower ℚ_[p] E ℂ_[p]],
      (∀ x : E, ‖algebraMap E ℂ_[p] x‖ < 1 → ‖algebraMap E ℂ_[p] x‖ ^ e ≤ ‖(p : ℚ_[p])‖) →
      ∀ (g : ℕ) (F : MvFormalGroup (placeSubring p (algebraMap E ℂ_[p])) g), F.IsComm →
        F.FrobeniusCongruence p D →
        ∀ (M : IntermediateField E ℂ_[p]) [FiniteDimensional E M] (w : Fin g → M),
          (∀ i, ‖(w i : ℂ_[p])‖ < 1) → ∀ r : ℝ, 1 ≤ r → D * (r + C) ≤ different p E M →
            ∀ i n, ‖PowerSeries.coeff n (traceSeries p F M w i)‖ ≤ (p : ℝ) ^ (-r) := by
  obtain ⟨C₁, hC₁⟩ := exists_norm_coeff_log_le p hD he
  obtain ⟨C₂, hC₂⟩ := exists_norm_trace_pow_le p he
  refine ⟨C₁ + max C₂ 0 + 1, fun E _ _ _ _ _ hE g F hF hFr M _ w hw r hr hrC i n => ?_⟩
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast (by omega : 1 ≤ D)
  set φ := (algebraMap E ℂ_[p]).comp (algebraMap (placeSubring p (algebraMap E ℂ_[p])) E)
  obtain ⟨ℓ, hℓ, hint⟩ := F.exists_isLogarithm φ hF
  -- `v_p(c_I) ≥ -v_p(|I|)`, since every `I_j c_I` is integral
  have hdeg : ∀ k (I : Fin g →₀ ℕ), ‖(I.degree : ℂ_[p]) * MvPowerSeries.coeff I (ℓ k)‖ ≤ 1 := by
    intro k I
    rw [Finsupp.degree_eq_sum, Nat.cast_sum, Finset.sum_mul]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ => ?_
    obtain ⟨a, ha⟩ := hint k I j
    rw [← ha]
    exact CpExt.mem_padicComplexInt_iff.1 a.2
  have hS : ∀ τ ∈ ((Finset.univ : Finset (M →ₐ[E] ℂ_[p])).toList.map
      fun τ i => PowerSeries.C (τ (w i)) * PowerSeries.X), ∀ j,
      MvPowerSeries.constantCoeff (τ j) = 0 := by
    intro τ hτ j
    obtain ⟨τ, -, rfl⟩ := List.mem_map.1 hτ
    show PowerSeries.constantCoeff (PowerSeries.C _ * PowerSeries.X) = 0
    simp
  refine norm_coeff_le_of_norm_coeff_subst_le p ℓ hℓ.2.1 hdeg _
    (F.constantCoeff_foldr_addVia φ _ hS) hr (fun k m => ?_) i n
  -- the coefficient of `T^m` in `ℓ_k(S(T))` is `∑_{|I| = m} c_I Tr_{M/E}(w^I)`
  have hl : (Finset.univ : Finset (M →ₐ[E] ℂ_[p])).toList.map
      (fun τ i => PowerSeries.C (τ (w i)) * PowerSeries.X) =
      ((Finset.univ : Finset (M →ₐ[E] ℂ_[p])).toList.map fun τ i => τ (w i)).map
        fun a i => PowerSeries.C (a i) * PowerSeries.X := by
    rw [List.map_map]; rfl
  rw [hl, F.coeff_subst_foldr_addVia φ hℓ]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun I _ => ?_
  rw [List.map_map, Finset.sum_map_toList]
  have htr : ∑ τ : M →ₐ[E] ℂ_[p], ((fun a : Fin g → ℂ_[p] => ∏ i, a i ^ I i) ∘
      fun τ i => τ (w i)) τ = algebraMap E ℂ_[p] (Algebra.trace E M (∏ i, w i ^ I i)) := by
    have : CharZero E := charZero_of_injective_algebraMap (algebraMap ℚ_[p] E).injective
    rw [trace_eq_sum_embeddings ℂ_[p]]
    simp [map_prod, map_pow]
  rw [htr, norm_mul]
  by_cases hI : I = 0
  · subst hI
    rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hℓ.1 k, norm_zero, zero_mul]
    positivity
  -- `t = t(I)`, the least `v_p(I_j)` over the support of `I`
  obtain ⟨i₀, hi₀, hmin⟩ := I.support.exists_min_image (fun j => padicValNat p (I j))
    (Finsupp.support_nonempty_iff.2 hI)
  have hi₀' : 0 < I i₀ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hi₀)
  set t := padicValNat p (I i₀)
  have hpt : 0 < p ^ t := pow_pos (Fact.out : p.Prime).pos t
  have hdvd : ∀ j, p ^ t ∣ I j := by
    intro j
    by_cases hj : I j = 0
    · simp [hj]
    · exact (padicValNat_dvd_iff_le hj).2 (hmin j (Finsupp.mem_support_iff.2 hj))
  -- `w^I = (w')^(p^t)` with `w'` in the maximal ideal
  set w' : M := ∏ j, w j ^ (I j / p ^ t) with hw'
  have hpow : w' ^ (p ^ t) = ∏ j, w j ^ I j := by
    rw [hw', ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun j _ => by rw [← pow_mul, Nat.div_mul_cancel (hdvd j)]
  have hw'1 : ‖(w' : ℂ_[p])‖ < 1 := by
    have hk : 1 ≤ I i₀ / p ^ t := (Nat.one_le_div_iff hpt).2
      (Nat.le_of_dvd hi₀' (hdvd i₀))
    rw [hw', IntermediateField.coe_prod, norm_prod,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
    refine (mul_le_of_le_one_right (norm_nonneg _)
      (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => ?_)).trans_lt ?_
    · rw [IntermediateField.coe_pow, norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (hw j).le
    · rw [IntermediateField.coe_pow, norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) (hw i₀) (by omega)
  have hwI : ‖((∏ j, w j ^ I j : M) : ℂ_[p])‖ ≤ 1 := by
    rw [IntermediateField.coe_prod, norm_prod]
    refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
    rw [IntermediateField.coe_pow, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hw j).le
  refine mul_le_of_bounds hp hD1 (by simpa using hrC) (norm_nonneg _)
    (hC₁ E hE g F hFr ℓ hℓ hdeg k I i₀ hi₀') ?_ ?_ (t := (t : ℝ))
  · calc _ ≤ (p : ℝ) ^ (1 - different p E M) * ‖((∏ j, w j ^ I j : M) : ℂ_[p])‖ :=
          norm_trace_le_of_different p M _
      _ ≤ (p : ℝ) ^ (1 - different p E M) := mul_le_of_le_one_right (by positivity) hwI
  · calc _ ≤ (p : ℝ) ^ C₂ * ‖((p ^ t : ℕ) : ℚ_[p])‖ := by
          rw [← hpow]; exact hC₂ E hE M w' hw'1 (p ^ t) hpt
      _ = (p : ℝ) ^ C₂ * (p : ℝ) ^ (-(t : ℝ)) := by
          rw [Nat.cast_pow, Padic.norm_p_pow, ← Real.rpow_intCast]
          push_cast; rfl

/-- **From `S(T)` to the group trace** (Lemma 2.2, `intnorms.tex`, lines 174–181). Let
`P ∈ A(M)` reduce to zero, with coordinates `w` in the maximal ideal of `M`. If every coefficient
of `S(T)` is divisible by `p^n` in `O_{ℂ_p}`, then the group trace `Tr_{M/E} P` is zero modulo
`p^n`.

Proof sketch. By naturality of the coordinates along the embeddings `τ : O_M → O_{ℂ_p}`, the
coordinates of `τ(P)` are `τ(w)`. By `coord_add`, the coordinates of the trace are `S(1)`. More
precisely, work over the Artinian quotient `R = O_{M'}/p^n` for a finite `M'/M` containing all
`τ(M)`, where power series can be evaluated at the nilpotent coordinates. The map
`X_τ ↦ T τ(w)` into `R[T]` followed by `T ↦ 1` is the evaluation at the `τ(w)`, and the
coefficients of the image of the iterated law are those of `S(T)` modulo `p^n`, which vanish. So
the coordinates of the trace over `R` vanish, and so does the trace. Mapping `R` to
`O_{ℂ_p}/p^n` gives the claim. -/
theorem exists_coord_reductionMod_pointTrace_eq_zero
    (𝒜 : A.GoodModel (placeSubring p (algebraMap E ℂ_[p]))) (χ : 𝒜.FormalCoordinates)
    (M : IntermediateField E ℂ_[p]) [FiniteDimensional E M] (P : A.Point M)
    (hP : 𝒜.reduction (W := PadicComplexInt p) rfl (A.map M.val P) = 0) :
    ∃ w : Fin χ.dim → M, (∀ i, ‖(w i : ℂ_[p])‖ < 1) ∧ ∀ n : ℕ,
      (∀ i m, ‖PowerSeries.coeff m (traceSeries p χ.law M w i)‖ ≤ ‖(p : ℂ_[p])‖ ^ n) →
        𝒜.reductionMod (W := PadicComplexInt p) rfl
          (Ideal.span {(p : PadicComplexInt p) ^ n}) (pointTrace p A M P) = 0 :=
  reductionMod_pointTrace_eq_zero_of_foldr p M 𝒜 χ P hP

end SectionConjecture.PartI
