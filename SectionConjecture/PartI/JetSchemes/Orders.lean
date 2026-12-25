import SectionConjecture.PartI.LogDifferential
import SectionConjecture.Ported.TauCeti.FieldTheory.FunctionField.Place.Expansion.Laurent.Derivative
import TauCeti.FieldTheory.FunctionField.Place.Existence

/-! # The obstruction to a differential divided by p on a curve -/

open scoped IntermediateField
open KaehlerDifferential TauCeti AlgebraicGeometry

namespace SectionConjecture.LogDifferential

variable {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K]
  {p : ℕ} [Fact p.Prime] [CharP k p] (hK : IsFunctionField k K)

include p in
/-- A uniformizer has a differential of order zero. -/
theorem coeff_divisorD_of_ord_one {t : K} (ht : Transcendental k t)
    [Algebra.IsSeparable k⟮t⟯ K] (P : Place k K) (h : P.ord t = 1) :
    (divisorD hK isIntegrallyClosedIn ht).coeff P = 0 := by
  let _ := ratFuncAlgebraOfTranscendental ht
  let _ := isScalarTower_ratFuncAlgebraOfTranscendental ht
  let _ := isFunctionField_iff_functionField.mp hK
  let _ := isSeparable_ratFuncAlgebraOfTranscendental ht
  have hX : algebraMap (RatFunc k) K RatFunc.X = t := algebraMap_ratFuncAlgebraOfTranscendental_X ht
  have he := natAbs_ord_eq_ramificationIdx P (by rw [hX, h]; decide)
  rw [hX, h] at he
  have he' : Place.ramificationIdx (RatFunc k) P = 1 := he.symm
  have htame : Place.IsTame k (RatFunc k) P := by
    rw [Place.isTame_iff_not_dvd_ramificationIdx k (RatFunc k) P (IsFunctionField.ratFunc k) p, he']
    exact Nat.not_dvd_of_pos_of_lt Nat.one_pos (Fact.out : p.Prime).one_lt
  have heq := (Place.ramificationIdx_eq_differentExponent_add_one_iff k (RatFunc k) P).mpr htame
  rw [coeff_divisorD hK isIntegrallyClosedIn ht P, h, sup_eq_right.mpr (by decide : (-1 : ℤ) ≤ 0)]
  omega

include p in
/-- Order of the change of parameter from a separating function to a uniformizer. -/
theorem ord_derivativeOfSeparating_of_ord_one {x t : K} (hx : Transcendental k x)
    [Algebra.IsSeparable k⟮x⟯ K] (ht : Transcendental k t)
    [Algebra.IsSeparable k⟮t⟯ K] (P : Place k K) (h : P.ord t = 1) :
    P.ord (derivativeOfSeparating hx t) = -(divisorD hK isIntegrallyClosedIn hx).coeff P := by
  have hex : IsIntegrallyClosedIn k K := isIntegrallyClosedIn
  have hn : derivativeOfSeparating hx t ≠ 0 := by
    intro he
    have hu := derivativeOfSeparating_smul_D hx t
    rw [he, zero_smul] at hu
    exact D_ne_zero_of_separating ht hu.symm
  have hchain := congrArg Subtype.val
    (Standard.weilDifferentialOfSeparating_eq_derivativeOfSeparating_smul hK hex hx ht)
  rw [coe_weilDifferentialSpaceModule_smul] at hchain
  have hω : ((weilDifferentialOfSeparating hK hx : ↥(weilDifferentialSpace k K)) :
      Module.Dual k ↥(repartitionSpace k K)) ≠ 0 := by
    simpa using weilDifferentialOfSeparating_ne_zero hK hx
  have hdiv : divisorD hK hex ht =
      Divisor.principal hK (Units.mk0 _ hn) + divisorD hK hex hx := by
    rw [divisorD, weilDifferentialDivisor_congr hK hex hchain _ _
      (repartitionDualMul_mem_weilDifferentialSpace hK ((Units.mk0 _ hn : Kˣ) : K)
        (weilDifferentialOfSeparating hK hx).2)
      (repartitionDualMul_ne_zero hK hn hω)]
    exact weilDifferentialDivisor_repartitionDualMul hK hex (weilDifferentialOfSeparating hK hx).2
      hω (Units.mk0 _ hn)
  have he := coeff_divisorD_of_ord_one (p := p) hK ht P h
  rw [hdiv, WeilDivisor.coeff_add, Divisor.coeff_principal, Units.val_mk0] at he
  exact eq_neg_of_add_eq_zero_left he

include p in
/-- Draft §2, lines 275–282. A Frobenius-semilinear differential on a curve of genus
at least two cannot send every local parameter to a regular differential unless it vanishes.
In a separating coordinate x, write its value at dx as z dx. -/
theorem eq_zero_of_regular_frobenius_differential (hg : 2 ≤ genus k K)
    (N : ℕ) (hN : 1 < N) {x : K} (hx : Transcendental k x) [Algebra.IsSeparable k⟮x⟯ K] (z : K)
    (hreg : ∀ P : Place k K, ∃ t : K, P.ord t = 1 ∧ D k K t ≠ 0 ∧
      ((derivativeOfSeparating hx t) ^ N * z ≠ 0 →
      0 ≤ P.ord ((derivativeOfSeparating hx t) ^ N * z) +
        (divisorD hK isIntegrallyClosedIn hx).coeff P)) :
    z = 0 := by
  by_contra hn
  have hle : ((N : ℤ) - 1) • divisorD hK isIntegrallyClosedIn hx ≤
      Divisor.principal hK (Units.mk0 z hn) := by
    refine WeilDivisor.le_iff.mpr fun P ↦ ?_
    obtain ⟨t, h, ht, hr⟩ := hreg P
    have htr := transcendental_of_D_ne_zero ht
    have : Algebra.IsSeparable k⟮t⟯ K := hK.isSeparable_adjoin_iff_D_ne_zero.mpr ht
    have hd : derivativeOfSeparating hx t ≠ 0 := by
      intro he
      have hu := derivativeOfSeparating_smul_D hx t
      rw [he, zero_smul] at hu
      exact ht hu.symm
    specialize hr (mul_ne_zero (pow_ne_zero N hd) hn)
    rw [P.ord_mul (pow_ne_zero _ hd) hn, P.ord_pow,
      ord_derivativeOfSeparating_of_ord_one (p := p) hK hx htr P h] at hr
    rw [WeilDivisor.coeff_zsmul, Divisor.coeff_principal, Units.val_mk0]
    linarith
  have hd := Divisor.degree_le_of_le hle
  rw [Divisor.degree_principal, Divisor.degree_zsmul, divisorD,
    degree_weilDifferentialDivisor] at hd
  exact (not_lt_of_ge hd) (mul_pos (by omega) (by omega))

end SectionConjecture.LogDifferential

namespace SectionConjecture.LocalCover

variable {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K]
  (p : ℕ) [Fact p.Prime] [CharP K p]

include p in
/-- A uniformizer on a curve over a perfect field is a separating element. -/
theorem uniformizer_separating (hK : IsFunctionField k K) (P : Place k K)
    {t : K} (ht : P.ord t = 1) :
    Transcendental k t ∧ Algebra.IsSeparable k⟮t⟯ K := by
  have : ExpChar K p := ExpChar.prime Fact.out
  apply hK.transcendental_and_isSeparable_adjoin_of_not_dvd_ord P.valuation p
  change ¬ (p : ℤ) ∣ P.ord t
  rw [ht]
  intro hd
  have hle := Int.le_of_dvd (by decide : (0 : ℤ) < 1) hd
  have hp := (Fact.out : p.Prime).two_le
  omega

end SectionConjecture.LocalCover

open scoped IntermediateField LaurentSeries PowerSeries
open TauCeti AlgebraicGeometry

namespace SectionConjecture.LocalCover

open LogDifferential

variable {k K : Type} [Field k] [Field K] [Algebra k K]

/-- Draft §2, lines 275–282. At a rational place, differentiation with respect
to a separating uniformizer preserves the local valuation ring. -/
theorem derivativeOfSeparating_mem_integers (P : Place k K) (hP : P.degree = 1)
    {t : K} (ht : P.ord t = 1) (htr : Transcendental k t)
    [Algebra.IsSeparable k⟮t⟯ K] {z : K} (hz : z ∈ P.integers) :
    derivativeOfSeparating htr z ∈ P.integers := by
  rw [P.mem_integers_iff, ← P.valuation_laurentSeriesExpansion hP ht,
    LaurentSeries.val_le_one_iff_eq_coe, P.laurentSeriesExpansion_derivativeOfSeparating hP ht htr]
  have h := P.laurentSeriesExpansion_coe hP ht (⟨z, hz⟩ : P.integers)
  change P.laurentSeriesExpansion hP ht z =
    (P.powerSeriesExpansion hP ht ⟨z, hz⟩ : LaurentSeries k) at h
  rw [h, ← PowerSeries.coe_derivative]
  exact ⟨_, rfl⟩

/-- Draft §2, lines 275–282. A nonzero differential of a local integral element
has nonnegative order, computed in any separating coordinate. -/
theorem ord_add_coeff_divisorD_nonneg_of_mem_integers
    [IsAlgClosed k] {p : ℕ} [Fact p.Prime] [CharP k p] (hK : IsFunctionField k K)
    (P : Place k K) {x : K} (hx : Transcendental k x) [Algebra.IsSeparable k⟮x⟯ K]
    {z : K} (hz : z ∈ P.integers) (hdz : derivativeOfSeparating hx z ≠ 0) :
    0 ≤ P.ord (derivativeOfSeparating hx z) + (divisorD hK isIntegrallyClosedIn hx).coeff P := by
  obtain ⟨t, -, ht⟩ := P.exists_ne_zero_ord_eq 1
  have hP := P.degree_eq_one_of_isAlgClosed_of_isFunctionField hK
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  obtain ⟨htr, htsep⟩ := uniformizer_separating p hK P ht
  let _ := htsep
  have hchain : derivativeOfSeparating hx z =
      derivativeOfSeparating htr z * derivativeOfSeparating hx t := by
    simpa only [smul_eq_mul] using
      (derivativeOfSeparating hx).apply_eq_derivativeOfSeparating_smul htr z
  have hdzt : derivativeOfSeparating htr z ≠ 0 := by
    intro he
    exact hdz (by rw [hchain, he, zero_mul])
  have hdxt : derivativeOfSeparating hx t ≠ 0 := by
    intro he
    exact hdz (by rw [hchain, he, mul_zero])
  rw [hchain, P.ord_mul hdzt hdxt,
    LogDifferential.ord_derivativeOfSeparating_of_ord_one (p := p) hK hx htr P ht,
    Int.neg_add_cancel_right]
  exact P.mem_integers_iff_ord_nonneg.mp
    (derivativeOfSeparating_mem_integers P hP ht htr hz)

end SectionConjecture.LocalCover

open scoped IntermediateField
open TauCeti
namespace SectionConjecture.LocalCover

variable {k K : Type} [Field k] [Field K] [Algebra k K] {p : ℕ} [Fact p.Prime] [CharP k p]
    (P : Place k K) (hP : P.degree = 1) {t : K} (ht : P.ord t = 1)
    (htr : Transcendental k t) [Algebra.IsSeparable k⟮t⟯ K]

include hP ht in
/-- The coefficient of degree p − 1 of an exact differential vanishes. The divided
differential of a Frobenius lift in a uniformizer therefore cannot vanish. -/
theorem dividedDifferential_ne_zero (z : K) :
    t ^ (p - 1) + derivativeOfSeparating htr z ≠ 0 := by
  intro he
  have h := congrArg (P.laurentSeriesExpansion hP ht) he
  rw [map_add, map_zero, P.laurentSeriesExpansion_derivativeOfSeparating hP ht htr,
    ← zpow_natCast, P.laurentSeriesExpansion_zpow_uniformizer] at h
  have hc := congrArg (fun u : LaurentSeries k ↦ u.coeff (↑(p - 1 : ℕ))) h
  have hp := (Fact.out : p.Prime).one_lt
  simp only [HahnSeries.coeff_add, HahnSeries.coeff_single, ite_true,
    LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff,
    Ring.choose_one_right, zsmul_eq_mul, HahnSeries.coeff_zero] at hc
  rw [show (↑(p - 1 : ℕ) : ℤ) + (↑(1 : ℕ) : ℤ) = ↑p by omega,
    Int.cast_natCast, CharP.cast_eq_zero, zero_mul, add_zero] at hc
  exact one_ne_zero hc

end SectionConjecture.LocalCover
