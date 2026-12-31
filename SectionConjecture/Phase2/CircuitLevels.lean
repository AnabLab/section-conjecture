import Mathlib.Topology.Instances.AddCircle.Real
import SectionConjecture.Phase2.NodeArcUniqueness
import SectionConjecture.Standard.ValuationProlongation

/-!
# Crossing a level on a circuit

For §4, `lem:stable-edge-root`, of *The p-adic section conjecture*
(6 October 2026). Two points at separated positive levels have distinct
restrictions. On a circuit through those restrictions, continuity of
one evaluation gives a point at any intermediate level. We can prolong
it to the algebraic closure while preserving rank one.
-/

namespace SectionConjecture.Phase2.DeepLevels

open scoped NNReal

section Order

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {π τ₁ τ₂ : Γ} {x₁ x₂ : ℝ}

/-- Strict separation of levels in any value group. Two intervening rational
cuts suffice even when neither endpoint is rational. -/
theorem IsLevel.value_lt_of_lt (h₁ : IsLevel π τ₁ x₁) (h₂ : IsLevel π τ₂ x₂)
    (hπ0 : 0 < π) (hπ1 : π < 1) (hx₁ : 0 < x₁) (hxx : x₁ < x₂) : τ₂ < τ₁ := by
  obtain ⟨i, n, hn, hi, hi'⟩ := exists_nat_div_btwn hx₁.le hxx
  obtain ⟨j, m, hm, hj, hj'⟩ := exists_nat_div_btwn (hx₁.trans hi).le hi'
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hij : i * m < j * n := by exact_mod_cast (div_lt_div_iff₀ hn' hm').mp hj
  have hlow := pow_le_pow_left₀ zero_le ((h₁ i n hn).2 hi) m
  have hhigh := pow_le_pow_left₀ zero_le ((h₂ j m hm).1 hj') n
  rw [← pow_mul, ← pow_mul] at hlow hhigh
  rw [Nat.mul_comm m n] at hhigh
  exact lt_of_pow_lt_pow_left₀ (n * m) zero_le
    ((hhigh.trans_lt (pow_lt_pow_right_of_lt_one₀ hπ0 hπ1 hij)).trans_le hlow)

end Order

variable {K D L : Type} [Field K] [Field D] [Field L] [Algebra K L]

/-- Rational cuts can be tested on any equivalent valuation. -/
theorem IsLevel.iff_of_equiv {Γ Δ : Type*} [LinearOrderedCommGroupWithZero Γ]
    [LinearOrderedCommGroupWithZero Δ] {v : Valuation K Γ} {w : Valuation K Δ}
    (he : v.IsEquiv w) (p u : K) (x : ℝ) :
    IsLevel (v p) (v u) x ↔ IsLevel (w p) (w u) x := by
  have hle : ∀ y z : K, v y ≤ v z ↔ w y ≤ w z := he
  simp only [IsLevel, ← map_pow, hle]

/-- Two separated levels have distinct restrictions to the field of
definition of the parameter. -/
theorem IsLevel.comap_ne_of_lt {V₁ V₂ : ValuationSubring L} {p : ℕ} {u : K} {x₁ x₂ : ℝ}
    (h₁ : IsLevel (V₁.valuation (p : L)) (V₁.valuation (algebraMap K L u)) x₁)
    (h₂ : IsLevel (V₂.valuation (p : L)) (V₂.valuation (algebraMap K L u)) x₂)
    (hπ0 : 0 < V₁.valuation (p : L)) (hπ1 : V₁.valuation (p : L) < 1)
    (hx₁ : 0 < x₁) (hxx : x₁ < x₂) :
    V₁.comap (algebraMap K L) ≠ V₂.comap (algebraMap K L) := by
  intro heq
  have he : (V₁.valuation.comap (algebraMap K L)).IsEquiv
      (V₂.valuation.comap (algebraMap K L)) := by
    apply Valuation.isEquiv_of_val_le_one
    intro y
    rw [Valuation.comap_apply, Valuation.comap_apply, V₁.valuation_le_one_iff,
      V₂.valuation_le_one_iff, ← ValuationSubring.mem_comap, ← ValuationSubring.mem_comap, heq]
  have hlevels := IsLevel.iff_of_equiv he p u x₂
  simp only [Valuation.comap_apply, map_natCast] at hlevels
  exact (lt_irrefl _) (h₁.value_lt_of_lt (hlevels.mpr h₂) hπ0 hπ1 hx₁ hxx)

variable [Algebra K D]

/-- The rational comparisons defining a level only depend on the valuation ring
on the field containing the parameter. -/
private theorem circuit_level_iff_of_restriction {V : ValuationSubring L} {v : Valuation D ℝ≥0}
    (h : ∀ y : K, v (algebraMap K D y) ≤ 1 ↔ algebraMap K L y ∈ V)
    (p : ℕ) (u : K) (x : ℝ) :
    IsLevel (v (p : D)) (v (algebraMap K D u)) x ↔
      IsLevel (V.valuation (p : L)) (V.valuation (algebraMap K L u)) x := by
  let a := v.comap (algebraMap K D)
  let d := V.valuation.comap (algebraMap K L)
  have he : a.IsEquiv d := by
    apply Valuation.isEquiv_of_val_le_one
    intro y
    exact (h y).trans (V.valuation_le_one_iff _).symm
  simpa only [a, d, Valuation.comap_apply, map_natCast] using IsLevel.iff_of_equiv he p u x

/-- A nontrivial real-valued valuation has rank one. Any element of value greater
than one has powers clearing all denominators. -/
private theorem circuit_isCoatom {M : Type*} [Field M] (w : Valuation M ℝ≥0)
    {z : M} (hz : 1 < w z) : IsCoatom w.valuationSubring := by
  refine ⟨fun htop ↦ ?_, fun Z hZ ↦ ?_⟩
  · have h : z ∈ w.valuationSubring := htop ▸ ValuationSubring.mem_top _
    exact hz.not_ge ((w.mem_valuationSubring_iff _).mp h)
  obtain ⟨t, htZ, ht⟩ := Set.exists_of_ssubset hZ
  have ht' : 1 < w t := lt_of_not_ge fun h ↦ ht ((w.mem_valuationSubring_iff _).mpr h)
  have ht0 : t ≠ 0 := w.pos_iff.mp (zero_lt_one.trans ht')
  refine eq_top_iff.mpr fun y _ ↦ ?_
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (w y) ht'
  have hy : y / t ^ n ∈ w.valuationSubring := by
    rw [Valuation.mem_valuationSubring_iff, map_div₀, map_pow]
    exact (div_le_one₀ (pow_pos (zero_lt_one.trans ht') _)).mpr hn.le
  rw [show y = y / t ^ n * t ^ n by rw [div_mul_cancel₀ _ (pow_ne_zero n ht0)]]
  exact mul_mem (hZ.le hy) (pow_mem htZ n)

variable [Algebra D L] [IsScalarTower K D L]

/-- A circuit meeting levels on both sides of a positive level meets that level.
Prolong the intermediate valuation to the algebraic closure preserving rank one. -/
theorem exists_intermediate_circuit_point [Algebra.IsAlgebraic D L] {p : ℕ} [Fact p.Prime]
    {u : K} {x₁ x x₂ : ℝ}
    (hx₁ : 0 < x₁) (hx₁x : x₁ < x) (hxx₂ : x < x₂)
    (v : AddCircle (1 : ℝ) → Valuation D ℝ≥0)
    (hc : ∀ y : D, Continuous fun s ↦ v s y)
    (hp : ∀ s, (v s (p : D) : ℝ) = (p : ℝ)⁻¹)
    {V₁ V₂ : ValuationSubring L}
    (hV₁ : IsLevel (V₁.valuation (p : L)) (V₁.valuation (algebraMap K L u)) x₁)
    (hV₂ : IsLevel (V₂.valuation (p : L)) (V₂.valuation (algebraMap K L u)) x₂)
    {b c : AddCircle (1 : ℝ)}
    (hb : ∀ y : K, v b (algebraMap K D y) ≤ 1 ↔ algebraMap K L y ∈ V₁)
    (hd : ∀ y : K, v c (algebraMap K D y) ≤ 1 ↔ algebraMap K L y ∈ V₂) :
    ∃ (s : AddCircle (1 : ℝ)) (U : ValuationSubring L),
      IsLevel (U.valuation (p : L)) (U.valuation (algebraMap K L u)) x ∧ IsCoatom U ∧
      (∀ y : D, v s y ≤ 1 ↔ algebraMap D L y ∈ U) ∧
      ∀ y : K, v s (algebraMap K D y) = v b (algebraMap K D y) →
        (algebraMap K L y ∈ U ↔ algebraMap K L y ∈ V₁) := by
  let ρ := (p : ℝ≥0)⁻¹
  have hp1 : 1 < (p : ℝ≥0) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hρ : 0 < ρ := inv_pos.mpr (zero_lt_one.trans hp1)
  have hρ' : ρ < 1 := inv_lt_one_of_one_lt₀ hp1
  have hn (s : AddCircle (1 : ℝ)) : v s (p : D) = ρ := by
    apply NNReal.eq
    simpa only [ρ, NNReal.coe_inv, NNReal.coe_natCast] using hp s
  have h₁ := (circuit_level_iff_of_restriction hb p u x₁).mpr hV₁
  have h₂ := (circuit_level_iff_of_restriction hd p u x₂).mpr hV₂
  rw [hn b] at h₁
  rw [hn c] at h₂
  have hm := isLevel_rpow hρ hρ' x
  have hmid : ρ ^ x ∈ Set.Icc (v c (algebraMap K D u)) (v b (algebraMap K D u)) :=
    ⟨(hm.value_lt_of_lt h₂ hρ hρ' (hx₁.trans hx₁x) hxx₂).le,
      (h₁.value_lt_of_lt hm hρ hρ' hx₁ hx₁x).le⟩
  obtain ⟨s, hs⟩ := intermediate_value_univ c b (hc (algebraMap K D u)) hmid
  change v s (algebraMap K D u) = ρ ^ x at hs
  have hlarge : 1 < v s (p : D)⁻¹ := by
    rw [map_inv₀, hn s]
    exact (one_lt_inv₀ hρ).mpr hρ'
  obtain ⟨w, hw⟩ := Standard.ValuationInterpolation.exists_prolongation L (v s) ⟨_, hlarge⟩
  have hmem (y : D) : v s y ≤ 1 ↔ algebraMap D L y ∈ w.valuationSubring := by
    rw [Valuation.mem_valuationSubring_iff, hw]
  have hbase (y : K) : v s (algebraMap K D y) ≤ 1 ↔ algebraMap K L y ∈ w.valuationSubring := by
    rw [IsScalarTower.algebraMap_apply K D L, ← hmem]
  have hwlarge : 1 < w (algebraMap D L (p : D)⁻¹) := by rwa [hw]
  refine ⟨s, w.valuationSubring, ?_, circuit_isCoatom w hwlarge, hmem, ?_⟩
  · apply (circuit_level_iff_of_restriction hbase p u x).mp
    rw [hn s, hs]
    exact hm
  · intro y hy
    rw [← hbase, hy, hb]

end SectionConjecture.Phase2.DeepLevels
