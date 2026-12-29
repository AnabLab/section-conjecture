import Mathlib.GroupTheory.ArchimedeanDensely
import SectionConjecture.Phase2.IrrationalValues

/-!
# Primitive values in a node chart

For §4, `lem:annular-unit` and `lem:stable-edge-root`, of *The p-adic
section conjecture* (6 October 2026). If the two branch coordinates have
product a nonzero constant and both have value below one, we approximate
local functions to arbitrary precision by rational functions of the first
coordinate. This identifies the generator at an irrational level with
the actual branch coordinate.
-/

namespace SectionConjecture.Phase2.DeepLevels

open scoped IntermediateField
open WeilCurves.FunctionField

variable {C A K Γ : Type} [Field C] [CommRing A] [Field K] [Algebra C K] [Algebra A K]
    [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ} {u w : K}

/-- If the local ring is generated modulo the two coordinates by the
constants, iterated substitution approximates every local function by
an element of `C(u)`. Both coordinates lie in that field since their
product is constant. -/
theorem exists_approximation_in_adjoin (hA : ∀ a : A, v (algebraMap A K a) ≤ 1)
    (hu : u ≠ 0) (huw : ∃ c : C, u * w = algebraMap C K c)
    (hgen : ∀ a : A, ∃ (c : C) (b d : A), algebraMap A K a =
      algebraMap C K c + u * algebraMap A K b + w * algebraMap A K d)
    (n : ℕ) (a : A) :
    ∃ y ∈ C⟮u⟯, v (y - algebraMap A K a) ≤ max (v u) (v w) ^ n := by
  have hu' := IntermediateField.mem_adjoin_simple_self C u
  have hw' : w ∈ C⟮u⟯ := by
    obtain ⟨c, hc⟩ := huw
    rw [show w = algebraMap C K c / u from (eq_div_iff hu).mpr ((mul_comm _ _).trans hc)]
    exact div_mem (C⟮u⟯.algebraMap_mem c) hu'
  induction n generalizing a with
  | zero => exact ⟨0, C⟮u⟯.zero_mem, by simpa using hA a⟩
  | succ n ih =>
    obtain ⟨c, b, d, e⟩ := hgen a
    obtain ⟨y, hy, hy'⟩ := ih b
    obtain ⟨z, hz, hz'⟩ := ih d
    refine ⟨algebraMap C K c + u * y + w * z,
      add_mem (add_mem (C⟮u⟯.algebraMap_mem c) (mul_mem hu' hy)) (mul_mem hw' hz), ?_⟩
    rw [e, show algebraMap C K c + u * y + w * z -
        (algebraMap C K c + u * algebraMap A K b + w * algebraMap A K d) =
        u * (y - algebraMap A K b) + w * (z - algebraMap A K d) by ring, pow_succ']
    apply v.map_add_le
    · rw [map_mul]
      exact mul_le_mul' (le_max_left _ _) hy'
    · rw [map_mul]
      exact mul_le_mul' (le_max_right _ _) hz'

/-- At an irrational level the branch coordinate itself gives a primitive
value. The expansion hypothesis says the constants surject onto the
quotient of the local ring by the two branch parameters. -/
theorem AtLevel.isValueGenerator_of_node [IsFractionRing A K] [MulArchimedean Γ]
    {O : ValuationSubring C} {ϖ : C} {x : ℝ} (h : AtLevel O ϖ u x v)
    (hT : HasTorsionValues O ϖ) (hϖ : ϖ⁻¹ ∉ O)
    (hu : Transcendental C u) (hx : 0 < x) (hxi : Irrational x)
    (hu' : v u < 1) (hw' : v w < 1) (huw : ∃ c : C, u * w = algebraMap C K c)
    (hA : ∀ a : A, v (algebraMap A K a) ≤ 1)
    (hgen : ∀ a : A, ∃ (c : C) (b d : A), algebraMap A K a =
      algebraMap C K c + u * algebraMap A K b + w * algebraMap A K d) :
    IsValueGenerator C v u := by
  have hu0 := ne_zero_of_transcendental hu
  refine ⟨hu0, ?_, fun _ _ ↦ h.eq_zero_of_zpow_eq hT hϖ hu0 hx hxi⟩
  have approx (a : A) (ha : algebraMap A K a ≠ 0) :
      ∃ y ∈ C⟮u⟯, v y = v (algebraMap A K a) := by
    obtain ⟨n, hn⟩ := exists_pow_lt₀ (max_lt hu' hw')
      (Units.mk0 _ ((Valuation.ne_zero_iff v).mpr ha))
    obtain ⟨y, hy, hy'⟩ := exists_approximation_in_adjoin hA hu0 huw hgen n a
    exact ⟨y, hy, v.map_eq_of_sub_lt (hy'.trans_lt hn)⟩
  intro g hg
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective A g
  obtain ⟨ha, hb⟩ := div_ne_zero_iff.mp hg
  obtain ⟨y, hy, hy'⟩ := approx a ha
  obtain ⟨z, hz, hz'⟩ := approx b hb
  have e : v (y / z) = v (algebraMap A K a / algebraMap A K b) := by
    rw [map_div₀, hy', hz', map_div₀]
  have h0 : y / z ≠ 0 := (Valuation.ne_zero_iff v).mp (by
    rw [e]
    exact (Valuation.ne_zero_iff v).mpr hg)
  obtain ⟨c, j, hc, ej⟩ := exists_monomial_of_mem_adjoin hT hϖ hu hx hxi (div_mem hy hz) h0
  exact ⟨c, j, hc, e.symm.trans (ej v h)⟩

/-- At a node where the two coordinates have constant product, a local
equation with branch multiplicities `a` and `b` has exponent `a - b` in the
first coordinate. Only the value of the equation matters, so a unit factor
is harmless. -/
theorem IsValueGenerator.node_pow_iff [IsAlgClosed C]
    (h : IsValueGenerator C v u) {c : C} (hc : c ≠ 0)
    (huw : v u * v w = v (algebraMap C K c)) {g : K} {a b : ℕ}
    (hg : v g = v u ^ a * v w ^ b) {ℓ : ℕ} (hℓ : 0 < ℓ) :
    (∃ z : K, v g = v z ^ ℓ) ↔ (ℓ : ℤ) ∣ ((a : ℤ) - b) := by
  have hu := (Valuation.ne_zero_iff v).mpr h.ne_zero
  apply h.exists_pow_iff_dvd hℓ (pow_ne_zero b hc)
  rw [hg, map_pow, map_pow, ← huw, mul_pow, zpow_sub₀ hu, zpow_natCast, zpow_natCast,
    mul_comm (v u ^ b), mul_assoc, mul_div_cancel₀ _ (pow_ne_zero b hu), mul_comm]

end SectionConjecture.Phase2.DeepLevels
