import SectionConjecture.Standard.WeilChainRule
import TauCeti.FieldTheory.FunctionField.Different.Tame
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.FieldTheory.FunctionField.Frobenius
import TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula

/-!
# The zeros of the special differential `df/f` (step D3.8 of #869, the count)

Let `k` be an algebraically closed field of characteristic `p`, and `K/k` a function field of
genus `g` with `2g < p`. Let `f ∈ K^×` not be a `p`-th power, with `p ∣ v_P(f)` at every place
`P`. This is the situation on the special fibre in draft §3 (`metrodisks.tex` l.62–80). There
`K = F_0` is the function field of the special fibre, and `f` is the residue of a function whose
divisor lies in `p^N Div`. Then the differential `ω = df/f` is regular and nonzero, so its zeros
have total order `2g − 2`. Each zero has order `b_P − 1 ≤ 2g − 2 < p − 2`.

`exists_zeros_logDifferential` states this in the form that D3.8
(`exists_residueDisks_kummer`, `MetroDisks.lean`) uses: a finite set `S` of places and integers
`b_P`, with `2 ≤ b_P < p` on `S`, `b_P = 1` off `S`, and `Σ_{P ∈ S} (b_P − 1) = 2g − 2`. The order
`b_P` is read off any local frame `a = f h^p` that is a unit at `P`: `v_P(a − a(P)) = b_P`. So
the expansion of `a` in a local parameter has first nonconstant term in degree `b_P`, which is
what D3.8 asks of the disks.

## Proof

`f` is separating, since it is not a `p`-th power
(`TauCeti.IsFunctionField.D_eq_zero_iff_mem_fieldRange_frobenius`). TauCeti attaches to it the
Weil differential `df`, with divisor `−2 (f)_∞ + Diff(K/k(f))`. Let `L = div(f^{−1}) + (df)`, the
divisor of `ω`. It has degree `2g − 2`.

* `L ≥ 0`. At a zero or pole of `f`, `p` divides `e(P | k(f)) = |v_P(f)|`, so `P` is wild over
  `k(f)` and the different exponent `d_P` is at least `e`. This gives
  `v_P(f) ≤ v_P(df)`, which is `L_P ≥ 0` (`ord_le_coeff_of_dvd`).
* The orders. Let `a = f h^p` with `v_P(a) = 0`, and `s = a − c` with `v_P(s) > 0`. Then
  `ds = h^p df` as Kähler differentials, since `d(h^p) = 0`. So `ds/df = h^p`, and by the chain
  rule (`Standard.weilDifferentialOfSeparating_eq_derivativeOfSeparating_smul`) also
  `L = div(a^{−1}) + (ds)`. At `P`, `L_P = v_P(ds) = d(P | k(s))`. As `L ≥ 0` and `deg L = 2g − 2`,
  `L_P ≤ 2g − 2`, so `e(P | k(s)) ≤ d + 1 < p` and `P` is tame over `k(s)`. Then
  `v_P(s) = e = d + 1 = L_P + 1` (`ord_eq_coeff_add_one`).

`S` is the support of `L`, and `b_P = L_P + 1`.
-/

open scoped IntermediateField
open KaehlerDifferential TauCeti AlgebraicGeometry

namespace SectionConjecture.LogDifferential

section RatFunc

variable {k : Type*} [Field k]

/-- On the rational function field, `X` has order at most `1` at every place: a place where `X`
has positive order is the place `X = 0`, where the order is `1`. -/
theorem ord_X_eq_one_of_pos {P : Place k (RatFunc k)} (h : 0 < P.ord (RatFunc.X : RatFunc k)) :
    P.ord (RatFunc.X : RatFunc k) = 1 := by
  classical
  rcases Place.eq_infty_or_exists_eq_adicOfIrreducible P with rfl | ⟨q, hq, rfl⟩
  · rw [Place.ord_infty, RatFunc.intDegree_X] at h
    omega
  · rw [Place.ord_adicOfIrreducible_X hq] at h ⊢
    split_ifs at h ⊢ <;> omega

/-- On the rational function field, `X` has order at least `−1` at every place: a place where
`X` has negative order is the place at infinity, where the order is `−1`. -/
theorem ord_X_eq_neg_one_of_neg {P : Place k (RatFunc k)}
    (h : P.ord (RatFunc.X : RatFunc k) < 0) : P.ord (RatFunc.X : RatFunc k) = -1 := by
  classical
  rcases Place.eq_infty_or_exists_eq_adicOfIrreducible P with rfl | ⟨q, hq, rfl⟩
  · rw [Place.ord_infty, RatFunc.intDegree_X]
  · rw [Place.ord_adicOfIrreducible_X hq] at h
    split_ifs at h <;> omega

variable {K : Type*} [Field K] [Algebra k K] [Algebra (RatFunc k) K]
  [IsScalarTower k (RatFunc k) K] [FiniteDimensional (RatFunc k) K]

/-- Let `K` be a finite extension of `k(X)` and `x` the image of `X`. At a zero or pole of `x`,
the ramification index over `k(X)` is the absolute value of the order of `x`. -/
theorem natAbs_ord_eq_ramificationIdx (P : Place k K)
    (h : P.ord (algebraMap (RatFunc k) K RatFunc.X) ≠ 0) :
    (P.ord (algebraMap (RatFunc k) K RatFunc.X)).natAbs = Place.ramificationIdx (RatFunc k) P := by
  rw [Place.ord_algebraMap_restrict k (RatFunc k) P RatFunc.X] at h ⊢
  have hm : (P.restrict k (RatFunc k)).ord (RatFunc.X : RatFunc k) ≠ 0 := right_ne_zero_of_mul h
  rcases hm.lt_or_gt with hneg | hpos
  · rw [ord_X_eq_neg_one_of_neg hneg]
    simp
  · rw [ord_X_eq_one_of_pos hpos]
    simp

end RatFunc

section Separating

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- Equal Weil differentials have equal divisors. -/
theorem weilDifferentialDivisor_congr (hK : IsFunctionField k K) (hex : IsIntegrallyClosedIn k K)
    {ω ω' : Module.Dual k ↥(repartitionSpace k K)} (h : ω = ω')
    (hmem : ω ∈ weilDifferentialSpace k K) (hω : ω ≠ 0) (hmem' : ω' ∈ weilDifferentialSpace k K)
    (hω' : ω' ≠ 0) :
    weilDifferentialDivisor hK hex hmem hω = weilDifferentialDivisor hK hex hmem' hω' := by
  subst h
  rfl

variable (hK : IsFunctionField k K) (hex : IsIntegrallyClosedIn k K) {x : K}
  (hx : Transcendental k x) [Algebra.IsSeparable k⟮x⟯ K]

/-- The divisor of the Weil differential `dx` of a separating element. -/
noncomputable abbrev divisorD : Divisor k K :=
  weilDifferentialDivisor hK hex (weilDifferentialOfSeparating hK hx).2
    (by simpa using weilDifferentialOfSeparating_ne_zero hK hx)

/-- The order of `dx` at `P` is `−2 max(−v_P(x), 0) + d(P | k(x))`
(`TauCeti.weilDifferentialDivisor_weilDifferentialOfSeparating`). -/
theorem coeff_divisorD (P : Place k K) :
    letI := ratFuncAlgebraOfTranscendental hx
    letI := isScalarTower_ratFuncAlgebraOfTranscendental hx
    letI := isFunctionField_iff_functionField.mp hK
    letI := isSeparable_ratFuncAlgebraOfTranscendental hx
    (divisorD hK hex hx).coeff P =
      -2 * (-P.ord x ⊔ 0) + (Place.differentExponent k (RatFunc k) P : ℤ) := by
  let _ := ratFuncAlgebraOfTranscendental hx
  let _ := isScalarTower_ratFuncAlgebraOfTranscendental hx
  let _ := isFunctionField_iff_functionField.mp hK
  let _ := isSeparable_ratFuncAlgebraOfTranscendental hx
  rw [divisorD, weilDifferentialDivisor_weilDifferentialOfSeparating, WeilDivisor.coeff_add,
    WeilDivisor.coeff_zsmul, Divisor.coeff_poles, Divisor.coeff_different, Units.val_mk0]

variable {p : ℕ} [CharP k p] [PerfectField k]

/-- **At a place where `p ∣ v_P(x)`, the order of `dx` is at least `v_P(x)`.** At a zero or a
pole of `x`, `p` divides the ramification index `|v_P(x)|` over `k(x)`, so `P` is wild and the
different exponent is at least the ramification index (Stichtenoth, Corollary 3.5.5:
`TauCeti.Place.ramificationIdx_le_differentExponent_iff`). -/
theorem ord_le_coeff_of_dvd (P : Place k K) (hp : (p : ℤ) ∣ P.ord x) :
    P.ord x ≤ (divisorD hK hex hx).coeff P := by
  let _ := ratFuncAlgebraOfTranscendental hx
  let _ := isScalarTower_ratFuncAlgebraOfTranscendental hx
  let _ := isFunctionField_iff_functionField.mp hK
  let _ := isSeparable_ratFuncAlgebraOfTranscendental hx
  rw [coeff_divisorD hK hex hx P]
  have hX : algebraMap (RatFunc k) K RatFunc.X = x := algebraMap_ratFuncAlgebraOfTranscendental_X hx
  set d := Place.differentExponent k (RatFunc k) P
  by_cases h0 : P.ord x = 0
  · rw [h0]
    simp
  -- `P` is wild over `k(x)`, so `e ≤ d`
  have he := natAbs_ord_eq_ramificationIdx P (hX ▸ h0)
  rw [hX] at he
  have hwild : Place.ramificationIdx (RatFunc k) P ≤ d := by
    refine (Place.ramificationIdx_le_differentExponent_iff k (RatFunc k) P).mpr ?_
    rw [Place.IsWild, Place.isTame_iff_not_dvd_ramificationIdx k (RatFunc k) P
      (IsFunctionField.ratFunc k) p, not_not, ← he]
    exact Int.natCast_dvd.mp hp
  have hed : ((P.ord x).natAbs : ℤ) ≤ d := by exact_mod_cast he ▸ hwild
  rcases lt_or_gt_of_ne h0 with hneg | hpos
  · rw [Int.ofNat_natAbs_of_nonpos hneg.le] at hed
    rw [sup_eq_left.mpr (by omega)]
    omega
  · rw [Int.natAbs_of_nonneg hpos.le] at hed
    rw [sup_eq_right.mpr (by omega)]
    omega

/-- **At a zero of `x` of small order, `x` is tame and `v_P(x) = v_P(dx) + 1`.** If `v_P(x) > 0`
and `v_P(dx) + 1 < p`, then the ramification index `e = v_P(x)` over `k(x)` is at most
`d + 1 < p` (Dedekind, Stichtenoth Theorem 3.5.1(a)), so `P` is tame and `e = d + 1`
(Stichtenoth Theorem 3.5.1(b)). -/
theorem ord_eq_coeff_add_one (P : Place k K) (hpos : 0 < P.ord x)
    (hlt : (divisorD hK hex hx).coeff P + 1 < p) :
    P.ord x = (divisorD hK hex hx).coeff P + 1 := by
  let _ := ratFuncAlgebraOfTranscendental hx
  let _ := isScalarTower_ratFuncAlgebraOfTranscendental hx
  let _ := isFunctionField_iff_functionField.mp hK
  let _ := isSeparable_ratFuncAlgebraOfTranscendental hx
  rw [coeff_divisorD hK hex hx P] at hlt ⊢
  have hX : algebraMap (RatFunc k) K RatFunc.X = x := algebraMap_ratFuncAlgebraOfTranscendental_X hx
  set d := Place.differentExponent k (RatFunc k) P
  rw [sup_eq_right.mpr (by omega)] at hlt ⊢
  have he := natAbs_ord_eq_ramificationIdx P (hX ▸ hpos.ne')
  rw [hX] at he
  have he' : P.ord x = (Place.ramificationIdx (RatFunc k) P : ℤ) := by
    rw [← he]
    exact (Int.natAbs_of_nonneg hpos.le).symm
  have hle := Place.ramificationIdx_le_differentExponent_add_one k (RatFunc k) P
  have hepos := Place.ramificationIdx_pos (RatFunc k) P
  -- `0 < e < p`, so `p ∤ e` and `P` is tame
  have htame : Place.IsTame k (RatFunc k) P := by
    rw [Place.isTame_iff_not_dvd_ramificationIdx k (RatFunc k) P (IsFunctionField.ratFunc k) p]
    exact Nat.not_dvd_of_pos_of_lt hepos (by omega)
  have heq := (Place.ramificationIdx_eq_differentExponent_add_one_iff k (RatFunc k) P).mpr htame
  omega

end Separating

section Count

variable {k K : Type*} [Field k] [IsAlgClosed k] [Field K] [Algebra k K]

/-- An algebraically closed field is algebraically closed in every extension field. -/
theorem isIntegrallyClosedIn : IsIntegrallyClosedIn k K := by
  refine isIntegrallyClosedIn_iff.mpr ⟨(algebraMap k K).injective, fun {x} hx => ?_⟩
  have : FiniteDimensional k k⟮x⟯ := IntermediateField.adjoin.finiteDimensional hx
  obtain ⟨c, hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := k⟮x⟯)).2
    (IntermediateField.AdjoinSimple.gen k x)
  exact ⟨c, by simpa using congrArg Subtype.val hc⟩

/-- Over an algebraically closed field, the degree of a divisor is the sum of its
coefficients. -/
theorem degree_eq_sum_coeff (hK : IsFunctionField k K) (L : Divisor k K) :
    Divisor.degree L = ∑ P ∈ L.support, L.coeff P := by
  rw [Divisor.degree_apply, Finsupp.sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  have : FiniteDimensional k P.ResidueField := P.finiteDimensional_residueField hK
  rw [P.degree_eq_one_of_isAlgClosed_of_isIntegral, Nat.cast_one, mul_one]
  rfl

/-- **The zeros of `df/f`** (draft §3, `metrodisks.tex` l.62–80; step D3.8 of #869). Let `k` be
algebraically closed of characteristic `p`, `K/k` a function field of genus `g` with `2g < p`, and
`f ∈ K^×` not a `p`-th power with `p ∣ v_P(f)` at every place `P`. Then there are a finite set `S`
of places and `b_P ∈ ℕ` such that:
* `2 ≤ b_P < p` for `P ∈ S`, and `b_P = 1` for `P ∉ S`;
* for every place `P`, `h ∈ K^×` and `c ∈ k` with `a = f h^p` a unit at `P` and `v_P(a − c) > 0`:
  `v_P(a − c) = b_P`;
* `Σ_{P ∈ S} (b_P − 1) + 2 = 2g`.

`S` is the set of zeros of `ω = df/f`, and `b_P − 1` the order of `ω` at `P`. -/
theorem exists_zeros_logDifferential {p : ℕ} [Fact p.Prime] [CharP k p]
    (hK : IsFunctionField k K) (hp : 2 * genus k K < p) (f : Kˣ)
    (hnp : ∀ b : K, b ^ p ≠ f) (hdiv : ∀ P : Place k K, (p : ℤ) ∣ P.ord (f : K)) :
    ∃ (S : Finset (Place k K)) (b : Place k K → ℕ),
      (∀ P ∈ S, 2 ≤ b P ∧ b P < p) ∧ (∀ P ∉ S, b P = 1) ∧
      (∀ (P : Place k K) (h : Kˣ) (c : k), P.ord ((f : K) * (h : K) ^ p) = 0 →
        0 < P.ord ((f : K) * (h : K) ^ p - algebraMap k K c) →
        P.ord ((f : K) * (h : K) ^ p - algebraMap k K c) = b P) ∧
      ∑ P ∈ S, (b P - 1) + 2 = 2 * genus k K := by
  have hex : IsIntegrallyClosedIn k K := isIntegrallyClosedIn
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  have : ExpChar K p := ExpChar.prime Fact.out
  -- `f` is separating, since it is not a `p`-th power.
  have hDf : D k K (f : K) ≠ 0 := by
    rw [ne_eq, hK.D_eq_zero_iff_mem_fieldRange_frobenius p]
    intro hmem
    obtain ⟨b, hb⟩ := RingHom.mem_fieldRange.mp hmem
    exact hnp b (by rw [← hb, frobenius_def])
  have hf : Transcendental k (f : K) := transcendental_of_D_ne_zero hDf
  have : Algebra.IsSeparable k⟮(f : K)⟯ K := hK.isSeparable_adjoin_iff_D_ne_zero.mpr hDf
  -- `L = div(f⁻¹) + (df)` is the divisor of `df/f`.
  set L : Divisor k K := Divisor.principal hK f⁻¹ + divisorD hK hex hf with hL
  have hLcoeff (P : Place k K) :
      L.coeff P = -P.ord (f : K) + (divisorD hK hex hf).coeff P := by
    rw [hL, WeilDivisor.coeff_add, Divisor.coeff_principal, Units.val_inv_eq_inv_val,
      Place.ord_inv]
  -- `L ≥ 0`
  have hLnonneg (P : Place k K) : 0 ≤ L.coeff P := by
    rw [hLcoeff]
    linarith [ord_le_coeff_of_dvd hK hex hf P (hdiv P)]
  -- `deg L = 2g − 2`
  have hdeg : ∑ P ∈ L.support, L.coeff P = 2 * (genus k K : ℤ) - 2 := by
    rw [← degree_eq_sum_coeff hK, hL, map_add, Divisor.degree_principal, zero_add, divisorD,
      degree_weilDifferentialDivisor]
  have hLle (P : Place k K) : L.coeff P ≤ 2 * (genus k K : ℤ) - 2 := by
    by_cases hP : P ∈ L.support
    · rw [← hdeg]
      exact Finset.single_le_sum (fun Q _ => hLnonneg Q) hP
    · rw [WeilDivisor.mem_support_iff, not_not] at hP
      rw [hP, ← hdeg]
      exact Finset.sum_nonneg fun Q _ => hLnonneg Q
  refine ⟨L.support, fun P => (L.coeff P).toNat + 1, fun P hP => ?_, fun P hP => ?_,
    fun P h c ha hs => ?_, ?_⟩
  · have h1 : L.coeff P ≠ 0 := WeilDivisor.mem_support_iff.mp hP
    have h2 := hLnonneg P
    have h3 := hLle P
    have h4 := Int.toNat_of_nonneg h2
    beta_reduce
    constructor <;> omega
  · rw [WeilDivisor.mem_support_iff, not_not] at hP
    simp [hP]
  · -- the frame `a = f h^p` and `s = a − c`
    set a : K := (f : K) * (h : K) ^ p with ha_def
    set s : K := a - algebraMap k K c with hs_def
    -- `ds = h^p df`, since `d(h^p) = 0` in characteristic `p`
    have hDs : (h : K) ^ p • D k K (f : K) = D k K s := by
      rw [hs_def, map_sub, Derivation.map_algebraMap, sub_zero, ha_def, Derivation.leibniz,
        Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul K p, CharP.cast_eq_zero, zero_smul,
        smul_zero, zero_add]
    have hpow : (h : K) ^ p ≠ 0 := pow_ne_zero _ h.ne_zero
    have hDs0 : D k K s ≠ 0 := hDs ▸ smul_ne_zero hpow hDf
    have hst : Transcendental k s := transcendental_of_D_ne_zero hDs0
    have : Algebra.IsSeparable k⟮s⟯ K := hK.isSeparable_adjoin_iff_D_ne_zero.mpr hDs0
    -- the chain rule: `(ds) = div(h^p) + (df)`
    have hderiv : derivativeOfSeparating hf s = (h : K) ^ p :=
      (eq_derivativeOfSeparating hf s _ hDs).symm
    have hchain := congrArg Subtype.val
      (Standard.weilDifferentialOfSeparating_eq_derivativeOfSeparating_smul hK hex hf hst)
    rw [coe_weilDifferentialSpaceModule_smul, hderiv] at hchain
    have hωf : ((weilDifferentialOfSeparating hK hf : ↥(weilDifferentialSpace k K)) :
        Module.Dual k ↥(repartitionSpace k K)) ≠ 0 := by
      simpa using weilDifferentialOfSeparating_ne_zero hK hf
    have hdivs : divisorD hK hex hst =
        Divisor.principal hK (Units.mk0 _ hpow) + divisorD hK hex hf := by
      rw [divisorD, weilDifferentialDivisor_congr hK hex hchain _ _
        (repartitionDualMul_mem_weilDifferentialSpace hK ((Units.mk0 _ hpow : Kˣ) : K)
          (weilDifferentialOfSeparating hK hf).2)
        (repartitionDualMul_ne_zero hK (Units.ne_zero (Units.mk0 _ hpow)) hωf)]
      exact weilDifferentialDivisor_repartitionDualMul hK hex (weilDifferentialOfSeparating hK hf).2
        hωf (Units.mk0 _ hpow)
    -- so `L_P = v_P(ds)`, since `a` is a unit at `P`
    have hLs : L.coeff P = (divisorD hK hex hst).coeff P := by
      have hord : P.ord a = P.ord (f : K) + P.ord ((h : K) ^ p) := by
        rw [ha_def, P.ord_mul f.ne_zero hpow]
      rw [hLcoeff, hdivs, WeilDivisor.coeff_add, Divisor.coeff_principal, Units.val_mk0]
      linarith
    have hlt : (divisorD hK hex hst).coeff P + 1 < p := by
      have := hLle P
      omega
    have key := ord_eq_coeff_add_one hK hex hst P hs hlt
    rw [key, ← hLs]
    push_cast
    rw [Int.toNat_of_nonneg (hLnonneg P)]
  · have hsum : ∑ P ∈ L.support, (((L.coeff P).toNat + 1 - 1 : ℕ) : ℤ) =
        2 * (genus k K : ℤ) - 2 := by
      rw [← hdeg]
      refine Finset.sum_congr rfl fun P _ => ?_
      rw [Nat.add_sub_cancel, Int.toNat_of_nonneg (hLnonneg P)]
    rw [← Nat.cast_sum] at hsum
    beta_reduce
    omega

end Count

end SectionConjecture.LogDifferential
