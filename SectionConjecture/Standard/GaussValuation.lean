import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Valuation.LocalSubring
import SectionConjecture.Foundations.RankOneValuation

/-!
# Gauss valuations of rational radius

A rank-one valuation of `K` and a radius `γ` in the divisible hull of its value group give the
Gauss valuation `|∑ cᵢ tⁱ| = maxᵢ |cᵢ| γ ^ i` of `K(t)`. It prolongs to any algebraic extension
of `K(t)` with rank one.

* `exists_valuationSubring_gauss`: the Gauss valuation of radius one in an element `s`
  transcendental over `K`, prolonged to any extension of `K(s)`. Every polynomial in `s` has the
  value of its largest coefficient.
* `exists_isCoatom_gauss_valuationSubring`: the Gauss valuation of radius `|u| ^ (a / r)` in an
  element `t` transcendental over `K`, prolonged with rank one to an algebraic extension of
  `K(t)`. It is the Gauss valuation of radius one in `s = t ^ e / c`, for suitable `e > 0` and
  `c ∈ K`.

The criteria for rank one are in `SectionConjecture.Foundations.RankOneValuation`.
-/

namespace SectionConjecture.Standard

open Polynomial
open scoped IntermediateField

/-- **The Gauss valuation of radius one extends.** Let `O` be a valuation subring of `K` and `s`
an element of an extension `L` transcendental over `K`. There is a valuation subring `V` of `L`
with `V ∩ K = O` and `|s|_V = 1` on which every polynomial in `s` has the value of its largest
coefficient: `|∑ cᵢ sⁱ|_V = maxᵢ |cᵢ|_V`. It dominates the localization of `O[s]` at
`m_O[s]`. -/
theorem exists_valuationSubring_gauss {K L : Type*} [Field K] [Field L] [Algebra K L]
    (O : ValuationSubring K) {s : L} (hs : Transcendental K s) :
    ∃ V : ValuationSubring L, (∀ c : K, algebraMap K L c ∈ V ↔ c ∈ O) ∧ V.valuation s = 1 ∧
      ∀ f : K[X], ∃ i, V.valuation (aeval s f) = V.valuation (algebraMap K L (f.coeff i)) ∧
        ∀ j, V.valuation (algebraMap K L (f.coeff j)) ≤
          V.valuation (algebraMap K L (f.coeff i)) := by
  classical
  let ι : O →+* K := O.subtype
  have hι : Function.Injective ι := Subtype.val_injective
  let θ : O[X] →+* L := eval₂RingHom ((algebraMap K L).comp ι) s
  have hθ (g : O[X]) : θ g = aeval s (g.map ι) := by
    rw [aeval_def, eval₂_map]
    rfl
  have hinj : Function.Injective θ := by
    rw [injective_iff_map_eq_zero]
    intro g hg
    by_contra hg0
    exact hs ⟨g.map ι, (Polynomial.map_ne_zero_iff hι).mpr hg0, (hθ g).symm.trans hg⟩
  let A := θ.range
  let e : O[X] ≃+* A := RingEquiv.ofBijective θ.rangeRestrict
    ⟨fun a b h ↦ hinj (congrArg Subtype.val h), θ.rangeRestrict_surjective⟩
  let π : O[X] →+* (IsLocalRing.ResidueField O)[X] := mapRingHom (IsLocalRing.residue O)
  let P : Ideal A := RingHom.ker (π.comp e.symm.toRingHom)
  have : P.IsPrime := RingHom.ker_isPrime _
  have hP (g : O[X]) : θ.rangeRestrict g ∈ P ↔ π g = 0 := by
    change π (e.symm (e g)) = 0 ↔ _
    rw [RingEquiv.symm_apply_apply]
  let B := LocalSubring.ofPrime A P
  obtain ⟨V, hBV, hloc⟩ := B.exists_le_valuationSubring
  have hmem (g : O[X]) : θ g ∈ V := hBV (LocalSubring.le_ofPrime A P (θ.mem_range_self g))
  have hunit (g : O[X]) (hg : π g ≠ 0) : V.valuation (θ g) = 1 := by
    have hu := (IsLocalization.AtPrime.isUnit_to_map_iff B.toSubring P (θ.rangeRestrict g)).mpr
      (mt (hP g).mp hg)
    obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp hu
    have hb' : θ g * (b : L) = 1 := congrArg Subtype.val hb
    have hbV : (b : L) ∈ V := hBV b.property
    have h1 := (V.valuation_le_one_iff _).mpr (hmem g)
    have h2 := (V.valuation_le_one_iff _).mpr hbV
    have h3 : V.valuation (θ g) * V.valuation (b : L) = 1 := by rw [← map_mul, hb', map_one]
    refine le_antisymm h1 ?_
    calc (1 : _) = V.valuation (θ g) * V.valuation (b : L) := h3.symm
      _ ≤ V.valuation (θ g) := mul_le_of_le_one_right zero_le h2
  have hlt (g : O[X]) (hg : π g = 0) : V.valuation (θ g) < 1 := by
    refine lt_of_le_of_ne ((V.valuation_le_one_iff _).mpr (hmem g)) fun h1 ↦ ?_
    have hu : IsUnit (⟨θ g, hmem g⟩ : V) := (V.valuation_eq_one_iff _).mpr h1
    have hu' : IsUnit (Subring.inclusion hBV (algebraMap A B.toSubring (θ.rangeRestrict g))) :=
      hu
    have := (IsLocalization.AtPrime.isUnit_to_map_iff B.toSubring P (θ.rangeRestrict g)).mp
      (hloc.map_nonunit _ hu')
    exact this ((hP g).mpr hg)
  have hθC (x : O) : θ (C x) = algebraMap K L x := eval₂_C _ _
  have hVO (c : K) : algebraMap K L c ∈ V ↔ c ∈ O := by
    refine ⟨fun hc ↦ ?_, fun hc ↦ hθC ⟨c, hc⟩ ▸ hmem (C ⟨c, hc⟩)⟩
    by_contra hcO
    have hc0 : c ≠ 0 := by rintro rfl; exact hcO O.zero_mem
    have hi : c⁻¹ ∈ O := (O.mem_or_inv_mem c).resolve_left hcO
    let x : O := ⟨c⁻¹, hi⟩
    have hx : x ∈ IsLocalRing.maximalIdeal O := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp hu
      have hy' : c⁻¹ * (y : K) = 1 := congrArg Subtype.val hy
      have : (y : K) = c := by
        rw [← inv_inv c]
        exact eq_inv_of_mul_eq_one_right hy'
      exact hcO (this ▸ y.property)
    have hπ : π (C x) = 0 := by
      simp [π, (IsLocalRing.residue_eq_zero_iff x).mpr hx]
    have h1 := hlt (C x) hπ
    rw [hθC] at h1
    have h2 := (V.valuation_le_one_iff _).mpr hc
    have h3 : V.valuation (algebraMap K L c⁻¹) * V.valuation (algebraMap K L c) = 1 := by
      rw [← map_mul, ← map_mul, inv_mul_cancel₀ hc0, map_one, map_one]
    exact absurd (h3.symm.trans_le (mul_le_of_le_one_right zero_le h2)) (not_le.mpr h1)
  refine ⟨V, hVO, ?_, fun f ↦ ?_⟩
  · have h := hunit X (by simp [π])
    rwa [show θ X = s from eval₂_X _ _] at h
  rcases eq_or_ne f 0 with rfl | hf
  · exact ⟨0, by simp, fun j ↦ by simp⟩
  obtain ⟨i, hi, hmax⟩ := f.support.exists_max_image
    (fun i ↦ V.valuation (algebraMap K L (f.coeff i))) (nonempty_support_iff.mpr hf)
  set c := f.coeff i
  have hc : c ≠ 0 := mem_support_iff.mp hi
  have hcv : V.valuation (algebraMap K L c) ≠ 0 := by
    rw [Valuation.ne_zero_iff, _root_.map_ne_zero]
    exact hc
  let g' := C c⁻¹ * f
  have hlift : g' ∈ lifts ι := by
    rw [lifts_iff_coeff_lifts]
    intro n
    refine ⟨⟨g'.coeff n, ?_⟩, rfl⟩
    rw [← hVO, ← V.valuation_le_one_iff]
    simp only [g', coeff_C_mul, map_mul, map_inv₀]
    by_cases hn : n ∈ f.support
    · rw [inv_mul_le_one₀ (zero_lt_iff.mpr hcv)]
      exact hmax n hn
    · rw [notMem_support_iff.mp hn, map_zero, map_zero, mul_zero]
      exact zero_le
  obtain ⟨g, hg⟩ := hlift
  replace hg : g.map ι = g' := hg
  have hgi : g.coeff i = 1 := by
    apply hι
    rw [← coeff_map, hg, coeff_C_mul, map_one, inv_mul_cancel₀ hc]
  have hπg : π g ≠ 0 := by
    intro h0
    have := congrArg (fun q ↦ q.coeff i) h0
    simp [π, hgi] at this
  have h1 := hunit g hπg
  rw [hθ, hg] at h1
  have hf' : f = C c * g' := by
    rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hc, C_1, one_mul]
  have hfs : V.valuation (aeval s f) = V.valuation (algebraMap K L c) := by
    rw [hf', aeval_mul, aeval_C, map_mul, h1, mul_one]
  refine ⟨i, hfs, fun j ↦ ?_⟩
  by_cases hj : j ∈ f.support
  · exact hmax j hj
  · rw [notMem_support_iff.mp hj, map_zero, map_zero]
    exact zero_le

/-- The value of `∑ cᵢ tⁱ` is at most the value of one of its terms. -/
private theorem exists_valuation_aeval_le {K L Γ₀ : Type*} [Field K] [Field L] [Algebra K L]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation L Γ₀) (t : L) (P : K[X]) :
    ∃ i, v (aeval t P) ≤ v (algebraMap K L (P.coeff i) * t ^ i) := by
  classical
  rcases eq_or_ne P 0 with rfl | hP
  · exact ⟨0, by simp⟩
  obtain ⟨i, -, hi⟩ := P.support.exists_max_image
    (fun i ↦ v (algebraMap K L (P.coeff i) * t ^ i)) (nonempty_support_iff.mpr hP)
  refine ⟨i, ?_⟩
  rw [aeval_def, eval₂_eq_sum, sum_def]
  exact v.map_sum_le hi

/-- If the nonzero terms of a finite sum have pairwise distinct values, no term has a larger value
than the sum. -/
private theorem valuation_le_sum_of_ne {L Γ₀ ι : Type*} [Field L]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation L Γ₀) {s : Finset ι} {f : ι → L}
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i ≠ 0 → f j ≠ 0 → v (f i) ≠ v (f j)) {i : ι}
    (hi : i ∈ s) : v (f i) ≤ v (∑ j ∈ s, f j) := by
  classical
  obtain ⟨j, hj, hmax⟩ := s.exists_max_image (fun i ↦ v (f i)) ⟨i, hi⟩
  rcases eq_or_ne (f j) 0 with h0 | h0
  · have := hmax i hi
    rw [h0, map_zero] at this
    exact this.trans zero_le
  rw [v.map_sum_eq_of_lt hj fun k hk ↦ ?_]
  · exact hmax i hi
  obtain ⟨hks, hkj⟩ := Finset.mem_sdiff.mp hk
  have hkj : k ≠ j := by simpa using hkj
  rcases eq_or_ne (f k) 0 with hk0 | hk0
  · rw [hk0, map_zero]
    exact zero_lt_iff.mpr ((v.ne_zero_iff).mpr h0)
  · exact lt_of_le_of_ne (hmax k hks) (h k hks j hj hkj hk0 h0)

/-- **The Gauss property in `t`.** Let `t ^ e = c s` with `c ∈ K` and `e > 0`, and let `v` be a
valuation of `L` with `|s| = 1` on which every polynomial in `s` has the value of its largest
coefficient. If no power `|t| ^ d` with `0 < d < e` is the value of an element of `K`, then
`|∑ Pᵢ tⁱ| = maxᵢ |Pᵢ tⁱ|`. Split `P(t)` by the residues of the exponents mod `e`: the part
with exponents `≡ j` is `t ^ j` times a polynomial in `s`, so its value lies in `|t| ^ j |K^×|`.
These cosets are distinct, so the value of the sum is the largest of the values of the parts. -/
private theorem valuation_coeff_mul_pow_le {K L Γ₀ : Type*} [Field K] [Field L] [Algebra K L]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation L Γ₀) {s t : L} {c : K} {e : ℕ}
    (he : 0 < e) (hts : t ^ e = algebraMap K L c * s) (hs : v s = 1)
    (hG : ∀ f : K[X], ∃ i, v (aeval s f) = v (algebraMap K L (f.coeff i)) ∧
      ∀ j, v (algebraMap K L (f.coeff j)) ≤ v (algebraMap K L (f.coeff i)))
    (hmin : ∀ d, 0 < d → d < e → ∀ k : K, k ≠ 0 → v t ^ d ≠ v (algebraMap K L k))
    (P : K[X]) (i : ℕ) :
    v (algebraMap K L (P.coeff i) * t ^ i) ≤ v (aeval t P) := by
  classical
  by_cases hi0 : P.coeff i = 0
  · rw [hi0, map_zero, zero_mul, map_zero]
    exact zero_le
  have hi : i ∈ P.support := mem_support_iff.mpr hi0
  -- the part of `P(t)` with exponents `≡ j` mod `e`, and the polynomial in `s` it comes from
  let B (j : ℕ) : L := ∑ n ∈ P.support with n % e = j, algebraMap K L (P.coeff n) * t ^ n
  let R (j : ℕ) : K[X] :=
    ∑ n ∈ P.support with n % e = j, monomial (n / e) (P.coeff n * c ^ (n / e))
  have hBR (j : ℕ) : B j = t ^ j * aeval s (R j) := by
    simp only [B, R, map_sum, aeval_monomial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have htn : t ^ n = t ^ j * (algebraMap K L c * s) ^ (n / e) := by
      rw [← hts, ← pow_mul, ← pow_add, ← (Finset.mem_filter.mp hn).2, Nat.mod_add_div]
    rw [htn, map_mul, map_pow]
    ring
  have hcoeff : (R (i % e)).coeff (i / e) = P.coeff i * c ^ (i / e) := by
    simp only [R, finsetSum_coeff, coeff_monomial]
    rw [Finset.sum_eq_single i]
    · simp
    · intro n hn hni
      refine ite_eq_right_iff.mpr fun h ↦ (hni ?_).elim
      rw [← Nat.mod_add_div n e, ← Nat.mod_add_div i e, (Finset.mem_filter.mp hn).2, h]
    · exact fun h ↦ (h (Finset.mem_filter.mpr ⟨hi, rfl⟩)).elim
  -- each nonzero part has its value in `|t| ^ j |K^×|`
  have hBval (j : ℕ) (hB : B j ≠ 0) :
      ∃ k : K, k ≠ 0 ∧ v (B j) = v t ^ j * v (algebraMap K L k) := by
    obtain ⟨m, hm, -⟩ := hG (R j)
    refine ⟨(R j).coeff m, fun h0 ↦ hB ?_, ?_⟩
    · rw [h0, map_zero, map_zero, Valuation.zero_iff] at hm
      rw [hBR, hm, mul_zero]
    · rw [hBR, map_mul, map_pow, hm]
  -- nonzero parts for distinct residues have distinct values
  have hne (j₁ j₂ : ℕ) (h12 : j₁ < j₂) (h2 : j₂ < e) (hB₁ : B j₁ ≠ 0) (hB₂ : B j₂ ≠ 0) :
      v (B j₁) ≠ v (B j₂) := by
    intro h
    obtain ⟨k₁, hk₁, hv₁⟩ := hBval j₁ hB₁
    obtain ⟨k₂, hk₂, hv₂⟩ := hBval j₂ hB₂
    have ht : v t ≠ 0 := fun h0 ↦ hB₂ ((Valuation.zero_iff v).mp (by
      rw [hv₂, h0, zero_pow (by omega), zero_mul]))
    have hk₂' : v (algebraMap K L k₂) ≠ 0 :=
      (Valuation.ne_zero_iff v).mpr ((_root_.map_ne_zero _).mpr hk₂)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h12.le
    apply hmin d (by omega) (by omega) (k₁ / k₂) (div_ne_zero hk₁ hk₂)
    rw [hv₁, hv₂, pow_add, mul_assoc] at h
    rw [map_div₀, map_div₀, mul_left_cancel₀ (pow_ne_zero _ ht) h, mul_div_cancel_right₀ _ hk₂']
  have hsum : aeval t P = ∑ j ∈ Finset.range e, B j := by
    rw [Finset.sum_fiberwise_of_maps_to fun n _ ↦ Finset.mem_range.mpr (Nat.mod_lt n he),
      aeval_def, eval₂_eq_sum, sum_def]
  calc v (algebraMap K L (P.coeff i) * t ^ i)
      = v t ^ (i % e) * v (algebraMap K L ((R (i % e)).coeff (i / e))) := by
        have hti : t ^ i = t ^ (i % e) * (algebraMap K L c * s) ^ (i / e) := by
          rw [← hts, ← pow_mul, ← pow_add, Nat.mod_add_div]
        rw [hcoeff, hti]
        simp only [map_mul, map_pow, hs, mul_one]
        exact mul_left_comm _ _ _
    _ ≤ v t ^ (i % e) * v (aeval s (R (i % e))) := by
        obtain ⟨m, hm, hmax⟩ := hG (R (i % e))
        rw [hm]
        gcongr
        exact hmax _
    _ = v (B (i % e)) := by rw [hBR, map_mul, map_pow]
    _ ≤ v (aeval t P) := by
        rw [hsum]
        refine valuation_le_sum_of_ne v (fun j₁ hj₁ j₂ hj₂ h12 hB₁ hB₂ ↦ ?_)
          (Finset.mem_range.mpr (Nat.mod_lt i he))
        rcases lt_or_gt_of_ne h12 with h | h
        · exact hne j₁ j₂ h (Finset.mem_range.mp hj₂) hB₁ hB₂
        · exact (hne j₂ j₁ h (Finset.mem_range.mp hj₁) hB₂ hB₁).symm

/-- **Standard result.** Gauss valuations of rational radius, prolonged to an algebraic
extension. Let `L` be algebraic over `K(t)` with `t` transcendental over `K`, and `W` a rank-one
valuation ring of `L` with `|u| < 1` for some `u ∈ K`. For integers `r > 0` and `a` there is a
rank-one valuation ring `V` of `L` with `V ∩ K = W ∩ K` and `|t| ^ r = |u| ^ a`, which is the
Gauss valuation on `K[t]`: `|∑ cᵢ tⁱ| = maxᵢ |cᵢ| |t| ^ i`.

Restricted to `K` the valuation of `W` has rank one, since it is nontrivial and its value group
is a subgroup of an archimedean group. For `γ` in the divisible hull of the value group, the
Gauss valuation with `v(t) = γ` is a valuation of `K(t)` extending `v` (N. Bourbaki,
*Commutative Algebra*, Chap. VI, §10, no. 1, Prop. 2; A. J. Engler and A. Prestel, *Valued
Fields* (Springer 2005), §2.2). Its value group is generated by that of `K` and `γ`, so it has
rank one. It prolongs to the algebraic extension `L` (Chevalley's extension theorem,
Engler–Prestel, §3.1), and the value group of the prolongation lies in the divisible hull
(*ibid.*, §3.2), so the prolongation still has rank one.

The proof reduces to radius one. Let `e > 0` be least such that `|u| ^ (a e / r)` is the value of
some `c ∈ K`, and prolong the Gauss valuation of radius one in `s = t ^ e / c`
(`exists_valuationSubring_gauss`). Then `|t| ^ e = |c|`, so `|t| ^ r = |u| ^ a`. Grouping the
terms of `P(t)` by their exponents mod `e` writes it as `∑_{j < e} t ^ j R_j(s)`, and the nonzero
terms have values in the distinct cosets `|t| ^ j |K^×|`, so `|P(t)|` is the largest of their
values, which is `maxᵢ |Pᵢ tⁱ|`. So the values of `K(t)`, and then those of `L`
(`exists_valuation_coeff_eq_mul_pow`), are torsion over those of `K`, and `V` has rank one
(`isCoatom_of_valuation_pow_eq`).

Mathlib has the real-valued Gauss norm of polynomials (`Polynomial.gaussNorm`,
`Polynomial.gaussNorm_mul`) and Chevalley extension for local subrings
(`LocalSubring.exists_le_valuationSubring`), but no Gauss valuation subring of `K(t)` and no rank
control of prolongations. TauCeti has the Gauss points of the closed unit disc as valuations of
restricted power series over a normed ring (`AlgebraicGeometry/AdicSpace/Spa/Polydisc/GaussPoint`),
and openai/math the Gauss norm on bounded Laurent series (`Gauss.exists_laurent`). The
ingredients of the proof, the Gauss valuation of radius one and the rank-one criterion, come from
the proof of `Phase2.exists_isCoatom_valuation_eq_pow` (radius `|p| ^ a` over `k̄`, in
`Phase2/ArbitraryRoots`), from which they were moved here and to `Foundations/RankOneValuation`.
-/
theorem exists_isCoatom_gauss_valuationSubring {K L : Type*} [Field K] [Field L] [Algebra K L]
    {t : L} (ht : Transcendental K t) [Algebra.IsAlgebraic K⟮t⟯ L]
    (W : ValuationSubring L) (hW : IsCoatom W) {u : K} (hu : (algebraMap K L u)⁻¹ ∉ W)
    {r : ℕ} (hr : 0 < r) (a : ℤ) :
    ∃ V : ValuationSubring L, IsCoatom V ∧
      (∀ c : K, algebraMap K L c ∈ V ↔ algebraMap K L c ∈ W) ∧
      V.valuation t ^ r = V.valuation (algebraMap K L u) ^ a ∧
      ∀ (P : K[X]) (i : ℕ),
        V.valuation (algebraMap K L (P.coeff i) * t ^ i) ≤ V.valuation (aeval t P) := by
  classical
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [map_zero, inv_zero] at hu
    exact hu W.zero_mem
  -- the least `e > 0` such that `|u| ^ (a e / r)` is the value of an element of `K`
  obtain ⟨e, ⟨he, c, hc, hce⟩, hmin⟩ : ∃ e : ℕ, (0 < e ∧ ∃ c : K, c ≠ 0 ∧
      W.valuation (algebraMap K L c) ^ r = W.valuation (algebraMap K L u) ^ (a * e)) ∧
      ∀ d < e, ¬ (0 < d ∧ ∃ c : K, c ≠ 0 ∧
        W.valuation (algebraMap K L c) ^ r = W.valuation (algebraMap K L u) ^ (a * d)) := by
    have hex : ∃ e : ℕ, 0 < e ∧ ∃ c : K, c ≠ 0 ∧
        W.valuation (algebraMap K L c) ^ r = W.valuation (algebraMap K L u) ^ (a * e) :=
      ⟨r, hr, u ^ a, zpow_ne_zero a hu0, by
        rw [map_zpow₀, map_zpow₀, ← zpow_natCast, ← zpow_mul]⟩
    exact ⟨Nat.find hex, Nat.find_spec hex, fun d hd ↦ Nat.find_min hex hd⟩
  -- the Gauss valuation of radius one in `s = t ^ e / c`
  have hc' : algebraMap K L c ≠ 0 := (_root_.map_ne_zero _).mpr hc
  set s := (algebraMap K L c)⁻¹ * t ^ e with hs_def
  have hts : t ^ e = algebraMap K L c * s := by rw [hs_def, mul_inv_cancel_left₀ hc']
  have hs : Transcendental K s := fun h ↦ ht.pow he (by
    rw [hts, ← Algebra.smul_def]
    exact h.smul c)
  obtain ⟨V, hVO, hVs, hG⟩ := exists_valuationSubring_gauss (W.comap (algebraMap K L)) hs
  have hKV (x : K) : algebraMap K L x ∈ V ↔ algebraMap K L x ∈ W :=
    (hVO x).trans ValuationSubring.mem_comap
  -- `V` and `W` compare the values of elements of `K` in the same way
  have hequiv : (V.valuation.comap (algebraMap K L)).IsEquiv
      (W.valuation.comap (algebraMap K L)) :=
    Valuation.isEquiv_iff_val_le_one.mpr fun {x} ↦ by
      simp only [Valuation.comap_apply, ValuationSubring.valuation_le_one_iff, hKV]
  have hpow (k : K) (n : ℤ) (m : ℕ) :
      V.valuation (algebraMap K L k) ^ m = V.valuation (algebraMap K L u) ^ n ↔
        W.valuation (algebraMap K L k) ^ m = W.valuation (algebraMap K L u) ^ n := by
    simpa only [Valuation.comap_apply, map_pow, map_zpow₀] using
      hequiv.eq_iff (r := k ^ m) (s := u ^ n)
  -- `|t| ^ r = |u| ^ a`, since `|t| ^ e = |c|`
  have hVe : V.valuation t ^ e = V.valuation (algebraMap K L c) := by
    rw [← map_pow, hts, map_mul, hVs, mul_one]
  have hVtr : V.valuation t ^ r = V.valuation (algebraMap K L u) ^ a := by
    refine pow_left_injective he.ne' ?_
    dsimp only
    rw [← pow_mul, mul_comm r e, pow_mul, hVe, (hpow c (a * e) r).mpr hce, ← zpow_natCast,
      ← zpow_mul]
  -- no smaller power of `|t|` is the value of an element of `K`
  have hminV (d : ℕ) (hd : 0 < d) (hde : d < e) (k : K) (hk : k ≠ 0) :
      V.valuation t ^ d ≠ V.valuation (algebraMap K L k) := by
    intro h
    refine hmin d hde ⟨hd, k, hk, (hpow k (a * d) r).mp ?_⟩
    rw [← h, ← pow_mul, mul_comm d r, pow_mul, hVtr, ← zpow_natCast, ← zpow_mul]
  have hgauss := valuation_coeff_mul_pow_le V.valuation he hts hVs hG hminV
  -- the values of `L` are torsion over those of `K`
  have hpoly (P : K[X]) (hP : aeval t P ≠ 0) :
      ∃ k : K, k ≠ 0 ∧ V.valuation (aeval t P ^ r) = V.valuation (algebraMap K L k) := by
    obtain ⟨i, hi⟩ := exists_valuation_aeval_le V.valuation t P
    have heq := le_antisymm hi (hgauss P i)
    have hPi : P.coeff i ≠ 0 := by
      intro h0
      rw [h0, map_zero, zero_mul, map_zero, Valuation.zero_iff] at heq
      exact hP heq
    refine ⟨P.coeff i ^ r * (u ^ a) ^ i,
      mul_ne_zero (pow_ne_zero _ hPi) (pow_ne_zero _ (zpow_ne_zero _ hu0)), ?_⟩
    rw [map_pow, heq]
    simp only [map_mul, map_pow, map_zpow₀, mul_pow]
    rw [← pow_mul, mul_comm i r, pow_mul, hVtr]
  have hfrac (z : K⟮t⟯) (hz : z ≠ 0) :
      ∃ k : K, k ≠ 0 ∧ V.valuation ((z : L) ^ r) = V.valuation (algebraMap K L k) := by
    obtain ⟨P, Q, hPQ⟩ := (IntermediateField.mem_adjoin_simple_iff K (z : L)).mp z.property
    have hz' : (z : L) ≠ 0 := fun h ↦ hz (Subtype.ext h)
    have hQ : aeval t Q ≠ 0 := fun h ↦ hz' (by rw [hPQ, h, div_zero])
    have hP : aeval t P ≠ 0 := fun h ↦ hz' (by rw [hPQ, h, zero_div])
    obtain ⟨kP, hkP, hvP⟩ := hpoly P hP
    obtain ⟨kQ, hkQ, hvQ⟩ := hpoly Q hQ
    refine ⟨kP / kQ, div_ne_zero hkP hkQ, ?_⟩
    rw [hPQ, div_pow, map_div₀, hvP, hvQ, map_div₀, map_div₀]
  have htor (y : L) (hy : y ≠ 0) : ∃ n : ℕ, 0 < n ∧ ∃ k : K, k ≠ 0 ∧
      V.valuation (y ^ n) = V.valuation (algebraMap K L k) := by
    obtain ⟨q, hq, hqy⟩ := Algebra.IsAlgebraic.isAlgebraic (R := K⟮t⟯) y
    have hq' : q.map (algebraMap K⟮t⟯ L) ≠ 0 :=
      (Polynomial.map_ne_zero_iff (algebraMap K⟮t⟯ L).injective).mpr hq
    have hqy' : (q.map (algebraMap K⟮t⟯ L)).eval y = 0 := by rwa [eval_map_algebraMap]
    obtain ⟨i, j, hij, hi, hj, hv⟩ := exists_valuation_coeff_eq_mul_pow V.valuation hq' hy hqy'
    simp only [coeff_map, IntermediateField.algebraMap_apply] at hi hj hv
    obtain ⟨ki, hki, hvi⟩ := hfrac (q.coeff i) fun h ↦ hi (by simp [h])
    obtain ⟨kj, hkj, hvj⟩ := hfrac (q.coeff j) fun h ↦ hj (by simp [h])
    refine ⟨(j - i) * r, Nat.mul_pos (Nat.sub_pos_of_lt hij) hr, ki / kj, div_ne_zero hki hkj,
      ?_⟩
    have hj' : V.valuation (q.coeff j : L) ≠ 0 := (Valuation.ne_zero_iff _).mpr hj
    calc V.valuation (y ^ ((j - i) * r)) = (V.valuation y ^ (j - i)) ^ r := by
          rw [pow_mul, map_pow, map_pow]
      _ = V.valuation ((q.coeff i : L) ^ r) / V.valuation ((q.coeff j : L) ^ r) := by
          rw [map_pow, map_pow, ← div_pow, hv, mul_div_cancel_left₀ _ hj']
      _ = V.valuation (algebraMap K L (ki / kj)) := by rw [hvi, hvj, map_div₀, map_div₀]
  exact ⟨V, isCoatom_of_valuation_pow_eq hW hu hKV htor, hKV, hVtr, hgauss⟩

end SectionConjecture.Standard
