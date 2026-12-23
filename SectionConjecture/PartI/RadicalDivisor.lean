import SectionConjecture.PartI.InertiaLift

/-!
# Divisibility of the divisor of an unramified radical

For the Abel map of the pointed cover in Lemma 9.3 (`lem:fibre`), an
inertia-invariant radical has a value in the value group of the geometric cover.
Use the least positive exponent for which the corresponding power of its value
belongs to that group. The terms of a power basis expansion have distinct nonzero
values, so conjugates preserve the valuation on the resulting simple extension.
-/

namespace SectionConjecture

open Polynomial

/-- If the `d`th power of a radical lies in the base field, its first `d` powers
span its simple extension. The coefficient list is padded with zeros if the
minimal polynomial has degree smaller than `d`. -/
theorem exists_sum_powers_of_mem_adjoin {F : Type} [Field F]
    (M : IntermediateField F (Ω F)) {d : ℕ} (hd : 0 < d) {u : Ω F}
    (hpow : u ^ d ∈ M) {z : Ω F} (hz : z ∈ IntermediateField.adjoin M ({u} : Set (Ω F))) :
    ∃ c : Fin d → M, ∑ i, (c i : Ω F) * u ^ i.val = z := by
  let b : M := ⟨u ^ d, hpow⟩
  let p : Polynomial M := X ^ d - C b
  have hp : aeval u p = 0 := by
    change aeval u ((X : Polynomial M) ^ d - C b) = 0
    rw [map_sub, map_pow, aeval_X, aeval_C]
    change u ^ d - u ^ d = 0
    exact sub_self _
  have hu : IsIntegral M u := ⟨p, monic_X_pow_sub_C b hd.ne', hp⟩
  let E := IntermediateField.adjoin M ({u} : Set (Ω F))
  let pb : PowerBasis M E := IntermediateField.adjoin.powerBasis hu
  have hdim : pb.dim ≤ d := by
    change (minpoly M u).natDegree ≤ d
    have h := natDegree_le_of_dvd (minpoly.dvd M u hp) (X_pow_sub_C_ne_zero hd b)
    change (minpoly M u).natDegree ≤ ((X : Polynomial M) ^ d - C b).natDegree at h
    rwa [natDegree_X_pow_sub_C] at h
  let z' : E := ⟨z, hz⟩
  let c (i : ℕ) : M := if hi : i < pb.dim then pb.basis.repr z' ⟨i, hi⟩ else 0
  have hc (i : Fin pb.dim) : c i.val = pb.basis.repr z' i := by
    simp only [c, dite_eq_left i.isLt]
  have hsum : (∑ i : Fin pb.dim, (c i.val : Ω F) * u ^ i.val) = z := by
    have he := congrArg (fun y : E ↦ (y : Ω F)) (pb.basis.sum_repr z')
    change E.val (∑ i, pb.basis.repr z' i • pb.basis i) = z at he
    rw [map_sum] at he
    rw [← he]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hc, Algebra.smul_def, map_mul, pb.basis_eq_pow, map_pow]
    rfl
  refine ⟨fun i ↦ c i.val, ?_⟩
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ (c i : Ω F) * u ^ i)]
  rw [← Finset.sum_subset (Finset.range_mono hdim)]
  · exact (Fin.sum_univ_eq_sum_range (fun i ↦ (c i : Ω F) * u ^ i) pb.dim).symm.trans hsum
  · intro i _ hi
    have hi' : ¬ i < pb.dim := fun h ↦ hi (Finset.mem_range.mpr h)
    simp [c, hi']

/-- In valuation descent for draft Lemma 9.3 (`lem:fibre`) and Corollary 9.4 (`cor:full`),
minimality separates the nonzero power-basis terms by valuation. An automorphism fixing the
coefficients and preserving the value of the radical preserves the value of their sum. -/
theorem valuation_eq_sum_of_minimal {F : Type} [Field F]
    (W : ValuationSubring (Ω F)) (M : IntermediateField F (Ω F)) {d : ℕ} (hd : 0 < d)
    {u : Ω F} (hu : u ≠ 0)
    (hmin : ∀ i : ℕ, 0 < i → i < d → ∀ y ∈ M, W.valuation u ^ i ≠ W.valuation y)
    (g : Gal(Ω F / F)) (hg : ∀ y ∈ M, g y = y) (hgu : W.valuation (g u) = W.valuation u)
    (c : Fin d → M) :
    W.valuation (g (∑ i, (c i : Ω F) * u ^ i.val)) =
      W.valuation (∑ i, (c i : Ω F) * u ^ i.val) := by
  let v := W.valuation
  have hgu' : v (g u) = v u := hgu
  let f (i : Fin d) : Ω F := (c i : Ω F) * u ^ i.val
  have hterm (i : Fin d) : v (g (f i)) = v (f i) := by
    simp only [f, map_mul, map_pow, hg _ (c i).property, hgu']
  have hne (i j : Fin d) (hij : i < j) (hj : f j ≠ 0) : v (f i) ≠ v (f j) := by
    intro hval
    have hcj : (c j : Ω F) ≠ 0 := left_ne_zero_of_mul hj
    have hdpos : 0 < j.val - i.val := Nat.sub_pos_of_lt hij
    have hdlt : j.val - i.val < d := (Nat.sub_le ..).trans_lt j.isLt
    refine hmin _ hdpos hdlt _ (M.div_mem (c i).property (c j).property) ?_
    change v u ^ (j.val - i.val) = v ((c i : Ω F) / (c j : Ω F))
    rw [map_div₀]
    apply (eq_div_iff ((map_ne_zero v).mpr hcj)).mpr
    apply mul_right_cancel₀ (pow_ne_zero i.val ((map_ne_zero v).mpr hu))
    have hp : v u ^ j.val = v u ^ i.val * v u ^ (j.val - i.val) := by
      rw [← pow_add, Nat.add_sub_of_le (show i.val ≤ j.val from hij.le)]
    calc
      _ = v (c j) * (v u ^ i.val * v u ^ (j.val - i.val)) := by ac_rfl
      _ = v (c i) * v u ^ i.val := by
        rw [← hp]
        simpa only [f, map_mul, map_pow] using hval.symm
  have hnonempty : (Finset.univ : Finset (Fin d)).Nonempty :=
    ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image Finset.univ (fun i : Fin d => v (f i)) hnonempty
  change v (g (∑ i, f i)) = v (∑ i, f i)
  rw [map_sum]
  by_cases hj0 : f j = 0
  · have hzero (i : Fin d) : f i = 0 := by
      have hi := hmax i (Finset.mem_univ i)
      rw [hj0, map_zero, le_zero_iff, map_eq_zero] at hi
      exact hi
    simp [hzero]
  · have hlt : ∀ i ∈ (Finset.univ : Finset (Fin d)) \ {j}, v (f i) < v (f j) := by
      intro i hi
      have hij : i ≠ j := by simpa only [Finset.mem_sdiff, Finset.mem_univ, true_and,
        Finset.mem_singleton] using hi
      by_cases hi0 : f i = 0
      · rw [hi0, map_zero]
        exact zero_lt_iff.mpr ((map_ne_zero v).mpr hj0)
      · refine lt_of_le_of_ne (hmax i (Finset.mem_univ i)) ?_
        rcases lt_or_gt_of_ne hij with h | h
        · exact hne i j h hj0
        · exact (hne j i h hi0).symm
    calc
      _ = v (g (f j)) := v.map_sum_eq_of_lt (f := fun i => g (f i)) hj
        (fun i hi => by simpa only [hterm] using hlt i hi)
      _ = v (f j) := hterm j
      _ = _ := (v.map_sum_eq_of_lt hj hlt).symm

/-- The valuation is preserved on the field generated by a radical of minimal
positive exponent modulo the base valuation, as in draft Lemma 9.3
(`lem:fibre`) and Corollary 9.4 (`cor:full`). -/
theorem valuation_eq_of_mem_adjoin_minimal {F : Type} [Field F]
    (W : ValuationSubring (Ω F)) (M : IntermediateField F (Ω F)) {d : ℕ} (hd : 0 < d)
    {u : Ω F} (hu : u ≠ 0) (hpow : u ^ d ∈ M)
    (hmin : ∀ i : ℕ, 0 < i → i < d → ∀ y ∈ M, W.valuation u ^ i ≠ W.valuation y)
    (g : Gal(Ω F / F)) (hg : ∀ y ∈ M, g y = y) (hgu : W.valuation (g u) = W.valuation u) :
    ∀ z ∈ IntermediateField.adjoin M ({u} : Set (Ω F)), W.valuation (g z) = W.valuation z := by
  intro z hz
  obtain ⟨c, hc⟩ := exists_sum_powers_of_mem_adjoin M hd hpow hz
  rw [← hc]
  exact valuation_eq_sum_of_minimal W M hd hu hmin g hg hgu c

end SectionConjecture

namespace SectionConjecture

open _root_.ValuationSubring IsLocalRing
open scoped Pointwise

/-- In the valuation descent of an unramified radical in Lemma 9.3 (`lem:fibre`) and
Corollary 9.4 (`cor:full`), a fixed element of the same valuation detects the radical.
The ratio of a radical and its conjugate is a constant root of unity, and its
residue is one. -/
theorem fixed_radical_of_unit_quotient {K F : Type} [Field K] [NumberField K]
    [Field F] [Algebra K F] (hF : IsCurveFunctionField K F) {P : Place K F}
    {W : ValuationSubring (Ω F)} (hW : LiesOver K F W P) {x u : Ω F}
    (hx : x ≠ 0) (hu : u ≠ 0) (hxu : W.valuation x = W.valuation u)
    {d : ℕ} (hd : 0 < d) (g : Gal(Ω F / F)) (hg : g • W = W) (hres : res K F g = 1)
    (hgx : g x = x) (hgd : g (u ^ d) = u ^ d) : g u = u := by
  let τ : decompositionSubgroup F W := ⟨g, MulAction.mem_stabilizer_iff.mpr hg⟩
  have hτ (y : W) : residue W (τ • y) = residue W y := by
    obtain ⟨c, hc, hy⟩ := exists_residue_eq_of_liesOver_curve hF hW y
    have hcfix : τ • (⟨c, hc⟩ : W) = ⟨c, hc⟩ := by
      apply Subtype.ext
      change g c = c
      rw [← res_apply_coe, hres]
      rfl
    rw [ResidueField.residue_smul, hy, ← ResidueField.residue_smul, hcfix]
  have hzv : W.valuation (x / u) = 1 := by
    rw [map_div₀, ← hxu, div_self ((Valuation.pos_iff _).mpr hx).ne']
  let z : W := ⟨x / u, (W.valuation_le_one_iff _).mp hzv.le⟩
  have hzunit : IsUnit z := (W.valuation_eq_one_iff z).mpr hzv
  have hzne : residue W z ≠ 0 := (hzunit.map (residue W)).ne_zero
  have hpow : (g u / u) ^ d = 1 := by
    rw [div_pow, ← map_pow, hgd, div_self (pow_ne_zero _ hu)]
  have hconstant : g u / u ∈ Kbar K F := by
    apply mem_algebraicClosure_iff.mpr
    exact (IsIntegral.of_pow hd (by rw [hpow]; exact isIntegral_one)).isAlgebraic
  let c : Kbar K F := ⟨g u / u, hconstant⟩
  let i : Kbar K F →+* W :=
    (Kbar K F).val.toRingHom.codRestrict W.toSubring (coe_mem_of_liesOver hW)
  have hmul : (τ • z) * i c = z := by
    apply Subtype.ext
    change g (x / u) * (g u / u) = x / u
    rw [map_div₀, hgx, div_mul_div_cancel₀ ((map_ne_zero g).mpr hu)]
  have hcres : residue W (i c) = 1 := by
    apply mul_left_cancel₀ hzne
    have he := congrArg (residue W) hmul
    rw [map_mul, hτ] at he
    simpa only [mul_one] using he
  have hc : c = 1 := ((residue W).comp i).injective (by
    rw [map_one]
    exact hcres)
  exact (div_eq_one_iff_eq hu).mp (congrArg Subtype.val hc)

end SectionConjecture

namespace SectionConjecture
open _root_.ValuationSubring
open scoped Pointwise

variable {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F]

/-- At every prolongation of a curve place, an unramified radical has a value
already attained on the geometric cover. This is the divisibility of the divisor
used in the Kummer argument for Lemma 9.3 (`lem:fibre`).

Choose the least positive power of the value attained in the base field and take a
radical `u` of that degree with the same value as `x`. Its conjugates yield the same
valuation on the simple extension, by distinctness of the values of the power basis
terms. Adjust the conjugating automorphism to preserve the place. It then fixes `x` by
inertia invariance and fixes `u` by reduction of the unit `x / u`. -/
theorem exists_same_value_of_unramified_radical (hF : IsCurveFunctionField K F)
    {P : Place K F} {W : ValuationSubring (Ω F)} (hW : LiesOver K F W P)
    (M : IntermediateField F (Ω F)) (hM : ∀ c : Kbar K F, (c : Ω F) ∈ M)
    {x : Ω F} (hI : ∀ τ ∈ inertiaKernel K F, τ x = x)
    {n : ℕ} (hn : 0 < n) (hxn : x ^ n ∈ M) :
    ∃ y ∈ M, W.valuation x = W.valuation y := by
  classical
  by_cases hx : x = 0
  · exact ⟨0, M.zero_mem, congrArg W.valuation hx⟩
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let p (i : ℕ) := 0 < i ∧ ∃ c ∈ M, W.valuation x ^ i = W.valuation c
  have hp : ∃ i, p i := ⟨n, hn, x ^ n, hxn, (map_pow W.valuation x n).symm⟩
  let d := Nat.find hp
  obtain ⟨hd, c, hc, hcv⟩ : p d := Nat.find_spec hp
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq c hd
  have huM : u ^ d ∈ M := hu.symm ▸ hc
  have hxu : W.valuation x = W.valuation u := by
    apply (pow_left_inj₀ zero_le zero_le hd.ne').mp
    rw [hcv, ← map_pow, hu]
  have hu0 : u ≠ 0 := by
    intro he
    rw [he, map_zero] at hxu
    exact hx ((map_eq_zero W.valuation).mp hxu)
  have hmin (i : ℕ) (hi : 0 < i) (hid : i < d) (y) (hy : y ∈ M) :
      W.valuation u ^ i ≠ W.valuation y := by
    rw [← hxu]
    exact fun h ↦ Nat.find_min hp hid ⟨hi, y, hy, h⟩
  refine ⟨u, ?_, hxu⟩
  rw [← InfiniteGalois.fixedField_fixingSubgroup M, IntermediateField.mem_fixedField_iff]
  intro g hg
  have hgm := (IntermediateField.mem_fixingSubgroup_iff M g).mp hg
  have hgu : W.valuation (g u) = W.valuation u := by
    apply (pow_left_inj₀ zero_le zero_le hd.ne').mp
    rw [← map_pow, ← map_pow, ← map_pow, hgm _ huM]
  let D := IntermediateField.adjoin M ({u} : Set (Ω F))
  have hle : M.toSubfield ≤ D.toSubfield :=
    fun z hz ↦ D.algebraMap_mem (⟨z, hz⟩ : M)
  have hbase : (algebraMap F (Ω F)).fieldRange ≤ D.toSubfield := by
    rintro _ ⟨z, rfl⟩
    exact hle (M.algebraMap_mem z)
  have hagree (z : Ω F) (hz : z ∈ D.toSubfield) : z ∈ W ↔ z ∈ g⁻¹ • W := by
    rw [mem_inv_pointwise_smul_iff, AlgEquiv.smul_def, ← W.valuation_le_one_iff,
      ← W.valuation_le_one_iff,
      valuation_eq_of_mem_adjoin_minimal W M hd hu0 huM hmin g hgm hgu z hz]
  obtain ⟨a, ha, haW⟩ := exists_smul_eq_of_agree_on_subfield D.toSubfield hbase W (g⁻¹ • W) hagree
  have huD : u ∈ D.toSubfield := IntermediateField.subset_adjoin M _ (Set.mem_singleton u)
  have hga (z : Ω F) (hz : z ∈ M) : (g * a) z = z := by
    rw [AlgEquiv.mul_apply, ha _ (hle hz), hgm _ hz]
  have hgW : (g * a) • W = W := by rw [mul_smul, haW, smul_inv_smul]
  have hres : res K F (g * a) = 1 := by
    refine AlgEquiv.ext fun z ↦ Subtype.ext ?_
    rw [res_apply_coe, hga _ (hM z)]
    rfl
  have hfix := hI (g * a) (mem_inertiaKernel_of_geometric_stabilizer hF hW _ hres hgW)
  have hall := fixed_radical_of_unit_quotient hF hW hx hu0 hxu hd (g * a) hgW hres hfix
    (hga _ huM)
  rwa [AlgEquiv.mul_apply, ha _ huD] at hall

end SectionConjecture
