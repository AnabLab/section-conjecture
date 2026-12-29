import Mathlib.NumberTheory.Padics.RingHoms
import SectionConjecture.PartI.SpecialFibrePoints
import SectionConjecture.Standard.ResidueRefinement

/-!
# Valuation rings over `ℤ_p`

Let `L` be an extension of `ℚ_p` and `W` a valuation ring of `L` with `ℤ_p ⊆ W` and `1/p ∉ W`. For
elements `c ∈ L` algebraic over `ℚ_p`: if `c ∈ W`, then the residue of `c` is algebraic over `𝔽_p`
(`exists_pow_sub_mem_of_isAlgebraic`), and if `c ≠ 0`, then a power of `c` has the value of a power
of `p` (`exists_valuation_pow_eq_zpow`). If `L` has transcendence degree at most one over `ℚ_p`,
then so has the residue field of `W` over `𝔽_p` (`isAlgebraic_adjoin_residue`).
-/

namespace SectionConjecture.Standard.PadicResidue

open CyclicNorm

variable {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] [Algebra ℚ_[p] L] {W : ValuationSubring L}
  (hA : ∀ a : ℚ_[p], ‖a‖ ≤ 1 → algebraMap ℚ_[p] L a ∈ W) (hp : (p : L)⁻¹ ∉ W)

omit [Fact p.Prime] [Algebra ℚ_[p] L] in
include hp in
theorem p_mem_nonunits : (p : L) ∈ W.nonunits := W.mem_nonunits_iff_or.mpr (.inr hp)

include hA hp in
theorem mem_nonunits_of_norm_lt_one {a : ℚ_[p]} (ha : ‖a‖ < 1) :
    algebraMap ℚ_[p] L a ∈ W.nonunits := by
  obtain ⟨b, hb⟩ := (PadicInt.norm_lt_one_iff_dvd ⟨a, ha.le⟩).mp ha
  have hab : a = b * p := by
    have := congrArg ((↑) : ℤ_[p] → ℚ_[p]) hb
    simpa [mul_comm] using this
  rw [hab, map_mul, map_natCast]
  exact mul_mem_nonunits W (hA b b.2) (p_mem_nonunits hp)

include hA in
theorem valuation_eq_one_of_norm {a : ℚ_[p]} (ha : ‖a‖ = 1) :
    W.valuation (algebraMap ℚ_[p] L a) = 1 := by
  have ha0 : a ≠ 0 := fun h => by simp [h] at ha
  refine le_antisymm ((W.valuation_le_one_iff _).mpr (hA a ha.le)) ?_
  have h1 := (W.valuation_le_one_iff _).mpr (hA a⁻¹ (by rw [norm_inv, ha, inv_one]))
  rwa [map_inv₀, map_inv₀, inv_le_one₀ (by simpa [zero_lt_iff] using ha0)] at h1

include hA in
/-- The value of an element of `ℚ_pˣ` is that of a power of `p`. -/
theorem exists_valuation_eq_zpow {a : ℚ_[p]} (ha : a ≠ 0) :
    ∃ m : ℤ, W.valuation (algebraMap ℚ_[p] L a) = W.valuation (p : L) ^ m := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  refine ⟨a.valuation, ?_⟩
  have h1 : ‖a / (p : ℚ_[p]) ^ a.valuation‖ = 1 := by
    rw [norm_div, Padic.norm_eq_zpow_neg_valuation ha, Padic.norm_p_zpow, div_self]
    exact zpow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have h2 := valuation_eq_one_of_norm hA h1
  rw [map_div₀, map_div₀, map_zpow₀, map_natCast, map_zpow₀] at h2
  refine (div_eq_one_iff_eq ?_).mp h2
  refine zpow_ne_zero _ ((Valuation.ne_zero_iff _).mpr ?_)
  rw [← map_natCast (algebraMap ℚ_[p] L)]
  exact (map_ne_zero _).mpr hp0

include hA in
/-- For `c ≠ 0` algebraic over `ℚ_p`, a power of `c` has the value of a power of `p`. -/
theorem exists_valuation_pow_eq_zpow {c : L} (hc : IsAlgebraic ℚ_[p] c) (hc0 : c ≠ 0) :
    ∃ (N : ℕ) (m : ℤ), 0 < N ∧ W.valuation c ^ N = W.valuation (p : L) ^ m := by
  classical
  obtain ⟨g, hg0, hg⟩ := hc
  rw [Polynomial.aeval_eq_sum_range] at hg
  simp_rw [Algebra.smul_def] at hg
  let f : ℕ → L := fun i => algebraMap ℚ_[p] L (g.coeff i) * c ^ i
  have hf0 {i : ℕ} (hi : g.coeff i ≠ 0) : f i ≠ 0 :=
    mul_ne_zero ((map_ne_zero _).mpr hi) (pow_ne_zero i hc0)
  obtain ⟨i, hi, hmax⟩ := g.support.exists_max_image (fun i => W.valuation (f i))
    (Polynomial.nonempty_support_iff.mpr hg0)
  have hi0 := Polynomial.mem_support_iff.mp hi
  obtain ⟨j, hj, hji, hij⟩ : ∃ j ∈ g.support, j ≠ i ∧
      W.valuation (f j) = W.valuation (f i) := by
    by_contra! hne
    have hs : ∑ i ∈ g.support, f i = 0 := by
      rw [← hg]
      refine Finset.sum_subset (fun i hi => Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp i hi))) fun i _ hi => ?_
      simp [f, Polynomial.notMem_support_iff.mp hi]
    have := Valuation.map_sum_eq_of_lt W.valuation hi fun j hj => by
      simp only [Finset.mem_sdiff, Finset.mem_singleton] at hj
      exact lt_of_le_of_ne (hmax j hj.1) (hne j hj.1 hj.2)
    rw [hs, map_zero] at this
    exact hf0 hi0 ((Valuation.zero_iff _).mp this.symm)
  obtain ⟨m, hm⟩ := exists_valuation_eq_zpow hA hi0
  obtain ⟨m', hm'⟩ := exists_valuation_eq_zpow hA (Polynomial.mem_support_iff.mp hj)
  simp only [f, map_mul, map_pow, hm, hm'] at hij
  have hv0 : W.valuation c ≠ 0 := (Valuation.ne_zero_iff _).mpr hc0
  have hpv : W.valuation (p : L) ≠ 0 := by
    rw [Valuation.ne_zero_iff, ← map_natCast (algebraMap ℚ_[p] L)]
    exact (map_ne_zero _).mpr (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have key {a b : ℕ} {r s : ℤ} (hab : a < b)
      (h : W.valuation (p : L) ^ r * W.valuation c ^ a =
        W.valuation (p : L) ^ s * W.valuation c ^ b) :
      ∃ (N : ℕ) (m : ℤ), 0 < N ∧ W.valuation c ^ N = W.valuation (p : L) ^ m := by
    refine ⟨b - a, r - s, Nat.sub_pos_of_lt hab, ?_⟩
    rw [zpow_sub₀ hpv, eq_div_iff (zpow_ne_zero _ hpv)]
    refine mul_right_cancel₀ (pow_ne_zero a hv0) ?_
    rw [h, mul_comm _ (W.valuation (p : L) ^ s), mul_assoc, ← pow_add, Nat.sub_add_cancel hab.le]
  rcases lt_or_gt_of_ne hji with h | h
  · exact key h hij
  · exact key h hij.symm

include hA hp in
/-- An element of `W` algebraic over `ℚ_p` has residue algebraic over `𝔽_p`. -/
theorem exists_pow_sub_mem_of_isAlgebraic {c : L} (hc : IsAlgebraic ℚ_[p] c) (hcW : c ∈ W) :
    ∃ n, 0 < n ∧ c ^ p ^ n - c ∈ W.nonunits := by
  classical
  obtain ⟨g, hg0, hg⟩ := hc
  obtain ⟨i, hi, hmax⟩ := g.support.exists_max_image (fun i => ‖g.coeff i‖)
    (Polynomial.nonempty_support_iff.mpr hg0)
  have hi0 := Polynomial.mem_support_iff.mp hi
  let b : ℕ → ℚ_[p] := fun j => g.coeff j / g.coeff i
  have hb (j : ℕ) : ‖b j‖ ≤ 1 := by
    rw [norm_div]
    refine div_le_one_of_le₀ ?_ (norm_nonneg _)
    by_cases hj : j ∈ g.support
    · exact hmax j hj
    · rw [Polynomial.notMem_support_iff.mp hj, norm_zero]
      exact norm_nonneg _
  have hz (j : ℕ) : ∃ z : ℤ, ‖(z : ℚ_[p]) - b j‖ < 1 := by
    obtain ⟨z, -, hz⟩ := PadicInt.exists_mem_range (⟨b j, hb j⟩ : ℤ_[p])
    refine ⟨z, ?_⟩
    rw [← norm_neg, neg_sub]
    have := (PadicInt.mem_nonunits).mp ((IsLocalRing.mem_maximalIdeal _).mp hz)
    change ‖b j - (((z : ℕ) : ℤ_[p]) : ℚ_[p])‖ < 1 at this
    rw [PadicInt.coe_natCast] at this
    exact_mod_cast this
  choose z hz using hz
  let f : Polynomial ℤ := ∑ j ∈ g.support, Polynomial.C (z j) * Polynomial.X ^ j
  refine ResidueRefinement.exists_pow_sub_mem_of_aeval (f := f) (p_mem_nonunits hp) hcW ?_ ?_
  · intro h0
    have h1 := congrArg (fun q => Polynomial.coeff q i) h0
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at h1
    have h2 : f.coeff i = z i := by simp [f, Polynomial.finsetSum_coeff, hi0]
    rw [h2, eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
    have h3 : b i = 1 := div_self hi0
    have h4 : ‖((z i : ℤ) : ℚ_[p])‖ < 1 := Padic.norm_intCast_lt_one_iff.mpr h1
    have h5 := hz i
    rw [h3] at h5
    have h6 : ‖(1 : ℚ_[p])‖ < 1 := by
      have := (Padic.nonarchimedean ((z i : ℤ) : ℚ_[p]) (-((z i : ℤ) - 1))).trans_lt
        (max_lt h4 (by rwa [norm_neg]))
      rwa [neg_sub, add_sub_cancel] at this
    simp at h6
  · have h1 : ∑ j ∈ g.support, algebraMap ℚ_[p] L (b j) * c ^ j = 0 := by
      have h2 : ∑ j ∈ g.support, algebraMap ℚ_[p] L (g.coeff j) * c ^ j = 0 := by
        rw [← hg, Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum]
      simp only [b, map_div₀, div_mul_eq_mul_div]
      rw [← Finset.sum_div, h2, zero_div]
    have h3 : Polynomial.aeval c f =
        ∑ j ∈ g.support, c ^ j * algebraMap ℚ_[p] L ((z j : ℚ_[p]) - b j) := by
      rw [← sub_zero (Polynomial.aeval c f), ← h1, map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp
      ring
    rw [h3]
    exact sum_mem fun j _ => mul_mem_nonunits W (pow_mem hcW j)
      (mem_nonunits_of_norm_lt_one hA hp (hz j))

/-- If `L` has transcendence degree at most one over `ℚ_p`, then the residue field of `W` is
algebraic over `𝔽_p(x)` for each transcendental element `x`. -/
theorem isAlgebraic_adjoin_residue {L : Type} [Field L] [Algebra ℚ_[p] L]
    (hL : Algebra.trdeg ℚ_[p] L ≤ 1) {W : ValuationSubring L}
    (hA : ∀ a : ℚ_[p], ‖a‖ ≤ 1 → algebraMap ℚ_[p] L a ∈ W) (hp : (p : L)⁻¹ ∉ W)
    [Algebra (ZMod p) (IsLocalRing.ResidueField W)] (x : IsLocalRing.ResidueField W)
    (hx : Transcendental (ZMod p) x) :
    Algebra.IsAlgebraic (IntermediateField.adjoin (ZMod p) {x}) (IsLocalRing.ResidueField W) := by
  let κ := IsLocalRing.ResidueField W
  let φ : ℤ_[p] →+* W := ((algebraMap ℚ_[p] L).comp PadicInt.Coe.ringHom).codRestrict W.toSubring
    fun a => hA a a.2
  let : Algebra ℤ_[p] W := φ.toAlgebra
  let : Algebra ℤ_[p] L := ((algebraMap ℚ_[p] L).comp PadicInt.Coe.ringHom).toAlgebra
  have : IsScalarTower ℤ_[p] ℚ_[p] L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower ℤ_[p] W L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsLocalHom (algebraMap ℤ_[p] W) := ⟨fun a ha => by
    by_contra hna
    have h1 : ‖(a : ℚ_[p])‖ < 1 := PadicInt.mem_nonunits.mp hna
    have h2 := mem_nonunits_of_norm_lt_one hA hp h1
    exact ((ValuationSubring.coe_mem_nonunits_iff (a := φ a)).mp h2) ha⟩
  have hle : Algebra.trdeg (IsLocalRing.ResidueField ℤ_[p]) κ ≤ 1 :=
    (ValuationRing.trdeg_residueField_le (O := ℤ_[p]) (k := ℚ_[p]) (F := L)).trans hL
  let ψ : ZMod p →+* IsLocalRing.ResidueField ℤ_[p] := PadicInt.residueField.symm.toRingHom
  let : Algebra (ZMod p) (IsLocalRing.ResidueField ℤ_[p]) := ψ.toAlgebra
  have : IsScalarTower (ZMod p) (IsLocalRing.ResidueField ℤ_[p]) κ :=
    IsScalarTower.of_algebraMap_eq fun a => RingHom.congr_fun (Subsingleton.elim _
      ((algebraMap (IsLocalRing.ResidueField ℤ_[p]) κ).comp ψ)) a
  have halg : Algebra.IsAlgebraic (ZMod p) (IsLocalRing.ResidueField ℤ_[p]) := ⟨fun y => by
    obtain ⟨a, rfl⟩ := PadicInt.residueField.symm.surjective y
    exact isAlgebraic_algebraMap (R := ZMod p) a⟩
  have htr := trdeg_add_eq (ZMod p) (IsLocalRing.ResidueField ℤ_[p]) (A := κ)
  rw [trdeg_eq_zero_iff.mpr halg, zero_add] at htr
  have hbasis : IsTranscendenceBasis (ZMod p) (fun _ : Unit => x) :=
    (algebraicIndependent_unique_type_iff.mpr hx).isTranscendenceBasis_of_lift_trdeg_le_of_finite
      (by rw [← htr]; simpa using hle)
  have := hbasis.isAlgebraic_field
  rwa [Set.range_const] at this

end SectionConjecture.Standard.PadicResidue
