import SectionConjecture.Foundations.FundamentalInequality
import SectionConjecture.Standard.ValuationConjugate
import SectionConjecture.Standard.WeaklyUnramifiedCompositum
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.Valuation.RamificationGroup

/-!
# A field is dense in its decomposition fields

Let `L` be an algebraic closure of a field `M` of characteristic zero and `W` a valuation subring
of `L` such that `O = W ∩ M` is a discrete valuation ring. Then `M` is dense in the decomposition
field `M^h` of `W` over `M`: for every `a ∈ M^h` there is `b ∈ M` with `a - b ∈ W`
(`exists_sub_mem_of_mem_decompositionField`); applied to `a / c` for `c ∈ M`, this gives `b` with
`a - b ∈ c W`. In other words, the henselization `M^h` of the discretely valued field `M` embeds
into the completion (A. J. Engler and A. Prestel, *Valued Fields*, §5.2, where the henselization is
shown to be an immediate extension).

**Proof.** Let `E = M(a) ⊆ M^h`. If an `M`-embedding `φ : E → L` satisfies `φ⁻¹(W) = W ∩ E`, it is
the inclusion: extend `φ` to `σ ∈ Gal(L/M)`; then `W` and `σ⁻¹ W` have the same trace on `E`, so
they are conjugate under `Gal(L/E)`, and `σ` is in the decomposition group of `W` up to an element
of `Gal(L/E)` (`comap_ne_of_ne`). By the Chinese remainder theorem some `y ∈ E` is `≡ 1` for `W`
and has all its other conjugates in the maximal ideal of `W`; the polynomial `1 - (1 - y ^ m) ^ m`
makes both congruences as good as we like. Then `b = Tr_{E/M}(y a) = y a + ∑_{φ ≠ 1} φ(y) φ(a)`
is close to `a`.
-/

open _root_.ValuationSubring
open scoped Pointwise

namespace SectionConjecture.Standard.DecompositionFieldDense

variable {M L : Type*} [Field M] [Field L] [Algebra M L]

/-- An `M`-embedding `φ` of a subfield `E` of the decomposition field of `W` into `L` that is not
the inclusion pulls `W` back to a valuation subring of `E` different from `W ∩ E`. -/
theorem comap_ne_of_ne [IsGalois M L] {W : ValuationSubring L} {E : IntermediateField M L}
    (hE : E ≤ IntermediateField.fixedField (decompositionSubgroup M W)) {φ : E →ₐ[M] L}
    (hφ : φ ≠ E.val) : W.comap (φ : E →+* L) ≠ W.comap (algebraMap E L) := by
  intro h
  refine hφ (AlgHom.ext fun x ↦ ?_)
  let σ : L ≃ₐ[M] L := AlgEquiv.ofBijective (φ.liftNormal L)
    (Algebra.IsAlgebraic.algHom_bijective _)
  have hσ (x : E) : σ x = φ x := φ.liftNormal_commutes L x
  obtain ⟨τ, hτ⟩ := exists_smul_eq_of_comap_eq (K := E) (W₁ := σ⁻¹ • W) (W₂ := W) (by
    rw [← h]
    ext x
    rw [mem_comap, mem_comap, mem_pointwise_smul_iff_inv_smul_mem, inv_inv]
    change σ x ∈ W ↔ φ x ∈ W
    rw [hσ])
  have hmem : (τ.restrictScalars M) * σ⁻¹ ∈ decompositionSubgroup M W := by
    change ((τ.restrictScalars M) * σ⁻¹) • W = W
    rw [mul_smul]
    exact hτ
  have h1 : (τ.restrictScalars M) (σ⁻¹ (x : L)) = x := hE x.2 ⟨_, hmem⟩
  have h2 : σ⁻¹ (x : L) = x := by
    apply τ.injective
    exact h1.trans (τ.commutes x).symm
  have h3 : σ (σ⁻¹ (x : L)) = x := by
    rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
  rw [h2, hσ] at h3
  exact h3

/-- If `W ∩ M` is a discrete valuation ring, the powers of an element of the maximal ideal of `W`
tend to zero, for `L / M` algebraic. -/
theorem exists_pow_le [Algebra.IsAlgebraic M L] {W : ValuationSubring L}
    [IsDiscreteValuationRing (W.comap (algebraMap M L))] {t : L} (ht : W.valuation t < 1) {c : M}
    (hc : c ≠ 0) : ∃ m : ℕ, ∀ n, m ≤ n → W.valuation t ^ n ≤ W.valuation (algebraMap M L c) := by
  set O := W.comap (algebraMap M L)
  suffices h : ∃ m : ℕ, W.valuation t ^ m ≤ W.valuation (algebraMap M L c) by
    obtain ⟨m, hm⟩ := h
    exact ⟨m, fun n hn ↦ (pow_le_pow_right_of_le_one' ht.le hn).trans hm⟩
  rcases eq_or_ne t 0 with rfl | ht0
  · exact ⟨1, by simp⟩
  by_cases hcO : c ∈ O
  swap
  · refine ⟨0, ?_⟩
    rw [pow_zero]
    exact (not_le.mp fun h ↦ hcO ((W.valuation_le_one_iff _).mp h)).le
  obtain ⟨n, hn, d, ⟨d, rfl⟩, hd⟩ := WeaklyUnramifiedCompositum.exists_pow_valuation_eq W.valuation
    (algebraMap M L).fieldRange (y := t)
    ((Algebra.IsIntegral.isIntegral (R := M) t).map_of_comp_eq
      (algebraMap M L).rangeRestrictField (.id L) rfl) ht0
  have hd1 : W.valuation (algebraMap M L d) < 1 := hd ▸ pow_lt_one₀ zero_le ht hn.ne'
  have hdO : d ∈ O := (W.valuation_le_one_iff _).mp hd1.le
  have hdm : (⟨d, hdO⟩ : O) ∈ IsLocalRing.maximalIdeal O := by
    rw [← ValuationSubring.coe_mem_nonunits_iff]
    exact FundamentalInequality.mem_nonunits_comap.mpr hd1
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hc' : (⟨c, hcO⟩ : O) ≠ 0 := fun h ↦ hc (congrArg Subtype.val h)
  obtain ⟨j, u, hj⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hc' hϖ
  rw [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton'] at hdm
  obtain ⟨g, hg⟩ := hdm
  obtain ⟨e, he⟩ : ∃ e : O, e * ⟨c, hcO⟩ = ⟨d, hdO⟩ ^ j :=
    ⟨g ^ j * (u⁻¹ : Oˣ), by rw [hj, mul_assoc, Units.inv_mul_cancel_left, ← mul_pow, hg]⟩
  refine ⟨n * j, ?_⟩
  have he' : (e : M) * c = d ^ j := congrArg Subtype.val he
  rw [pow_mul, hd, ← map_pow, ← map_pow, ← he', map_mul, map_mul]
  exact mul_le_of_le_one_left' ((W.valuation_le_one_iff _).mpr e.2)

/-- Every element of an algebraic extension `L / M` has a denominator in `M`, for a valuation
subring of `L`. -/
theorem exists_mul_le_one [Algebra.IsAlgebraic M L] (W : ValuationSubring L) (x : L) :
    ∃ c : M, c ≠ 0 ∧ W.valuation (algebraMap M L c) ≤ 1 ∧
      W.valuation (algebraMap M L c * x) ≤ 1 := by
  rcases le_or_gt (W.valuation x) 1 with hx | hx
  · exact ⟨1, one_ne_zero, by simp, by simpa using hx⟩
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hx
  obtain ⟨n, hn, _, ⟨d, rfl⟩, hd⟩ := WeaklyUnramifiedCompositum.exists_pow_valuation_eq W.valuation
    (algebraMap M L).fieldRange (y := x)
    ((Algebra.IsIntegral.isIntegral (R := M) x).map_of_comp_eq
      (algebraMap M L).rangeRestrictField (.id L) rfl) hx0
  have hxd : W.valuation x ≤ W.valuation (algebraMap M L d) := hd ▸ le_self_pow₀ hx.le hn.ne'
  have hd0 : 0 < W.valuation (algebraMap M L d) := zero_lt_one.trans (hx.trans_le hxd)
  refine ⟨d⁻¹, inv_ne_zero fun h ↦ ?_, ?_, ?_⟩
  · simp [h] at hd0
  · rw [map_inv₀, map_inv₀]
    exact inv_le_one_of_one_le₀ (hx.le.trans hxd)
  · rw [map_mul, map_inv₀, map_inv₀]
    exact inv_mul_le_one_of_le₀ hxd zero_le

/-- `1 - u ^ m` is a multiple of `1 - u` in `W`, for `u ∈ W`. -/
theorem valuation_one_sub_pow_le {W : ValuationSubring L} {u : L} (hu : u ∈ W) (m : ℕ) :
    W.valuation (1 - u ^ m) ≤ W.valuation (1 - u) := by
  obtain ⟨q, hq⟩ := sub_dvd_pow_sub_pow (1 : W) ⟨u, hu⟩ m
  have h : 1 - u ^ m = (1 - u) * q := by simpa using congrArg Subtype.val hq
  rw [h, map_mul]
  exact mul_le_of_le_one_right' ((W.valuation_le_one_iff _).mpr q.2)

/-- **`M` is dense in the decomposition field of `W`** if `W ∩ M` is a discrete valuation ring: the
henselization of a discretely valued field embeds into its completion. -/
theorem exists_sub_mem_of_mem_decompositionField [CharZero M] [IsAlgClosure M L]
    (W : ValuationSubring L) [IsDiscreteValuationRing (W.comap (algebraMap M L))] {a : L}
    (ha : a ∈ IntermediateField.fixedField (decompositionSubgroup M W)) :
    ∃ b : M, a - algebraMap M L b ∈ W := by
  classical
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed M
  have : Algebra.IsAlgebraic M L := IsAlgClosure.isAlgebraic
  have : IsGalois M L := {}
  set O := W.comap (algebraMap M L)
  set E := IntermediateField.adjoin M {a}
  have hE : E ≤ IntermediateField.fixedField (decompositionSubgroup M W) :=
    IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr ha)
  have : FiniteDimensional M E :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral a)
  let a' : E := ⟨a, IntermediateField.mem_adjoin_simple_self M a⟩
  -- the traces of `W` on `E` under the embeddings of `E`
  let w : Set.range (fun φ : E →ₐ[M] L ↦ W.comap (φ : E →+* L)) → ValuationSubring E :=
    Subtype.val
  have hw (i) : (w i).comap (algebraMap M E) = O := by
    obtain ⟨_, φ, rfl⟩ := i
    ext x
    change φ (algebraMap M E x) ∈ W ↔ algebraMap M L x ∈ W
    rw [φ.commutes]
  let : Algebra O E := ((algebraMap M E).comp (algebraMap O M)).toAlgebra
  have : IsScalarTower O M E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨y, hy, hy1, hyφ⟩ := FundamentalInequality.exists_approx hw Subtype.val_injective
    ⟨_, E.val, rfl⟩ 1
  have hnon (φ : E →ₐ[M] L) {x : E} (hx : x ∈ (W.comap (φ : E →+* L)).nonunits) :
      W.valuation (φ x) < 1 := by
    let := (φ : E →+* L).toAlgebra
    exact FundamentalInequality.mem_nonunits_comap.mp hx
  replace hy1 : W.valuation (1 - (y : L)) < 1 := by
    rw [Valuation.map_sub_swap]
    rw [← sub_eq_zero, ← map_one (IsLocalRing.residue _), ← map_sub,
      IsLocalRing.residue_eq_zero_iff, ← ValuationSubring.coe_mem_nonunits_iff] at hy1
    simpa using hnon E.val hy1
  replace hyφ (φ : E →ₐ[M] L) (hφ : φ ≠ E.val) : W.valuation (φ y) < 1 := by
    exact hnon φ (hyφ ⟨_, φ, rfl⟩ fun h ↦ comap_ne_of_ne hE hφ (congrArg Subtype.val h))
  -- a common denominator of the conjugates of `a`
  obtain ⟨c, hc0, hc1, hc⟩ : ∃ c : M, c ≠ 0 ∧ W.valuation (algebraMap M L c) ≤ 1 ∧
      ∀ φ : E →ₐ[M] L, W.valuation (algebraMap M L c * φ a') ≤ 1 := by
    choose c hc0 hc1 hc using fun φ : E →ₐ[M] L ↦ exists_mul_le_one (M := M) W (φ a')
    refine ⟨∏ φ, c φ, Finset.prod_ne_zero_iff.mpr fun φ _ ↦ hc0 φ, ?_, fun φ ↦ ?_⟩
    · rw [map_prod, map_prod]
      exact Finset.prod_le_one fun φ _ ↦ hc1 φ
    · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ φ), map_mul (algebraMap M L), mul_right_comm,
        map_mul W.valuation, map_prod, map_prod]
      exact mul_le_one' (hc φ) (Finset.prod_le_one fun ψ _ ↦ hc1 ψ)
  -- improve the approximation
  obtain ⟨z, hz1, hzφ⟩ : ∃ z : E, W.valuation (1 - (z : L)) ≤ W.valuation (algebraMap M L c) ∧
      ∀ φ : E →ₐ[M] L, φ ≠ E.val → W.valuation (φ z) ≤ W.valuation (algebraMap M L c) := by
    obtain ⟨m₀, hm₀⟩ := exists_pow_le hy1 hc0
    choose! m hm using fun (φ : E →ₐ[M] L) (hφ : φ ≠ E.val) ↦ exists_pow_le (hyφ φ hφ) hc0
    let N := m₀ + ∑ φ, m φ
    have hyW : (y : L) ∈ W := by
      have := W.sub_mem W.one_mem ((W.valuation_le_one_iff _).mp hy1.le)
      rwa [sub_sub_cancel] at this
    refine ⟨1 - (1 - y ^ N) ^ N, ?_, fun φ hφ ↦ ?_⟩
    · have h : 1 - ((1 - (1 - y ^ N) ^ N : E) : L) = (1 - (y : L) ^ N) ^ N := by
        push_cast
        ring
      rw [h, map_pow]
      exact (pow_le_pow_left' (valuation_one_sub_pow_le hyW N) N).trans
        (hm₀ N (Nat.le_add_right _ _))
    · have hφW : φ y ^ N ∈ W := W.pow_mem ((W.valuation_le_one_iff _).mp (hyφ φ hφ).le) N
      rw [map_sub φ, map_pow φ, map_sub φ, map_pow φ, map_one φ]
      refine (valuation_one_sub_pow_le (W.sub_mem W.one_mem hφW) N).trans ?_
      rw [sub_sub_cancel, map_pow]
      exact hm φ hφ N ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ φ)).trans (Nat.le_add_left _ _))
  have hmul {u x : L} (hu : W.valuation u ≤ W.valuation (algebraMap M L c))
      (hx : W.valuation (algebraMap M L c * x) ≤ 1) : u * x ∈ W := by
    rw [← W.valuation_le_one_iff, map_mul]
    rw [map_mul] at hx
    exact (mul_le_mul_left hu _).trans hx
  refine ⟨Algebra.trace M E (z * a'), ?_⟩
  rw [trace_eq_sum_embeddings L, ← Finset.add_sum_erase _ _ (Finset.mem_univ E.val), ← sub_sub]
  refine W.sub_mem ?_ (sum_mem fun φ hφ ↦ ?_)
  · have h : a - E.val (z * a') = (1 - (z : L)) * a := by
      change a - (z : L) * a = _
      ring
    rw [h]
    exact hmul hz1 (hc E.val)
  · rw [map_mul]
    exact hmul (hzφ φ (Finset.ne_of_mem_erase hφ)) (hc φ)

end SectionConjecture.Standard.DecompositionFieldDense
