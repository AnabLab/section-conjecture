import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Valuation.ExtendToLocalization
import Mathlib.Topology.UnitInterval
import SectionConjecture.Standard.NodeValuation

/-!
# The valuation arc of a split regular node

For the skeleton of §4, `lem:stable-edge-root`, of *The p-adic section
conjecture* (6 October 2026). Join the two component valuations by
letting the values of the parameters vary with fixed product. Continuity
on rational functions reduces to a finite maximum for each numerator and
denominator.
-/

noncomputable section

namespace SectionConjecture.Standard.NodeExpansion

open scoped NNReal unitInterval

variable {A : Type*} [CommRing A] [IsDomain A] [IsLocalRing A] [IsNoetherianRing A]
    {u w : A} (H : Parameters u w) (hm : IsLocalRing.maximalIdeal A = Ideal.span {u, w})

/-- Monomial valuations vary continuously on the local ring. -/
theorem continuous_valuation {T : Type*} [TopologicalSpace T] (c : T → Weights)
    (hx : Continuous fun t ↦ (c t).x) (hy : Continuous fun t ↦ (c t).y) (a : A) :
    Continuous fun t ↦ valuation (c t) H hm a := by
  obtain ⟨E⟩ := exists_expansion hm a
  simp_rw [valuation_eq_size _ H hm E]
  exact Continuous.finset_sup_apply (s := E.support) (f := fun i t ↦ weight (c t) i)
    fun i _ ↦ (hx.pow i.1).mul (hy.pow i.2)

variable (K : Type*) [Field K] [Algebra A K] [IsFractionRing A K]

/-- Extend a monomial valuation to the fraction field. -/
def fractionValuation (c : Weights) : Valuation K ℝ≥0 :=
  (valuation c H hm).extendToLocalization (S := nonZeroDivisors A)
    (fun _ h ↦ (valuation_pos c H hm (mem_nonZeroDivisors_iff_ne_zero.mp h)).ne') K

/-- Restriction to the local ring recovers the given valuation. -/
theorem fractionValuation_map (c : Weights) (a : A) :
    fractionValuation H hm K c (algebraMap A K a) = valuation c H hm a :=
  Valuation.extendToLocalization_apply_map_apply ..

/-- Pointwise continuity persists on passing to the fraction field. -/
theorem continuous_fractionValuation {T : Type*} [TopologicalSpace T] (c : T → Weights)
    (hx : Continuous fun t ↦ (c t).x) (hy : Continuous fun t ↦ (c t).y) (a : K) :
    Continuous fun t ↦ fractionValuation H hm K (c t) a := by
  obtain ⟨b, d, hd, rfl⟩ := IsFractionRing.div_surjective A a
  simp_rw [map_div₀, fractionValuation_map]
  exact (continuous_valuation H hm c hx hy b).div (continuous_valuation H hm c hx hy d)
    fun t ↦ (valuation_pos (c t) H hm (mem_nonZeroDivisors_iff_ne_zero.mp hd)).ne'

variable {ρ : ℝ≥0} (hρ : 0 < ρ) (hρ' : ρ < 1)

/-- Logarithmic interpolation with product `ρ`. -/
def arcWeights (t : I) : Weights where
  x := ρ ^ (t : ℝ)
  y := ρ ^ (1 - (t : ℝ))
  x_pos := NNReal.rpow_pos hρ
  y_pos := NNReal.rpow_pos hρ
  x_le := NNReal.rpow_le_one hρ'.le t.property.1
  y_le := NNReal.rpow_le_one hρ'.le (sub_nonneg.mpr t.property.2)

/-- The path from the component `w = 0` to the component `u = 0`. -/
def arc (t : I) : Valuation K ℝ≥0 :=
  fractionValuation H hm K (arcWeights hρ hρ' t)

/-- Each rational function has continuous value along the arc. -/
theorem continuous_arc (a : K) : Continuous fun t ↦ arc H hm K hρ hρ' t a := by
  have hc : Continuous (fun t : ℝ ↦ ρ ^ t) :=
    continuous_iff_continuousAt.mpr fun _ ↦
      Filter.Tendsto.nnrpow tendsto_const_nhds Filter.tendsto_id (Or.inl hρ.ne')
  exact continuous_fractionValuation H hm K (arcWeights hρ hρ')
    (hc.comp continuous_subtype_val) (hc.comp (continuous_const.sub continuous_subtype_val)) a

/-- Value of the first parameter. -/
theorem arc_left (t : I) :
    arc H hm K hρ hρ' t (algebraMap A K u) = ρ ^ (t : ℝ) :=
  (fractionValuation_map ..).trans (valuation_left _ H hm)

/-- Value of the second parameter. -/
theorem arc_right (t : I) :
    arc H hm K hρ hρ' t (algebraMap A K w) = ρ ^ (1 - (t : ℝ)) :=
  (fractionValuation_map ..).trans (valuation_right _ H hm)

/-- The value of the smoothing parameter is constant. -/
theorem arc_mul (t : I) : arc H hm K hρ hρ' t (algebraMap A K (u * w)) = ρ := by
  rw [map_mul, map_mul, arc_left, arc_right, ← NNReal.rpow_add hρ.ne',
    add_sub_cancel, NNReal.rpow_one]

/-- The first parameter separates all points, including the endpoints. -/
theorem arc_injective : Function.Injective (arc H hm K hρ hρ') := by
  intro t s h
  have he := congrArg (fun v : Valuation K ℝ≥0 ↦ v (algebraMap A K u)) h
  simp only [arc_left, NNReal.rpow_right_inj hρ.ne' hρ'.ne] at he
  exact Subtype.ext he

include hρ' in
private theorem component_value (c : Weights) {r : A} (hr : valuation c H hm r = ρ)
    (hsmall : ∀ i, weight c i < 1 → r ∣ u ^ i.1 * w ^ i.2) {a : A} (ha : a ≠ 0) :
    valuation c H hm a = ρ ^ multiplicity r a := by
  have hfin : FiniteMultiplicity r a := by
    by_contra h
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (valuation_pos c H hm ha) hρ'
    obtain ⟨b, hb⟩ := FiniteMultiplicity.not_iff_forall.mp h n
    rw [hb, map_mul, map_pow, hr] at hn
    exact hn.not_ge (mul_le_of_le_one_right zero_le (valuation_le_one c H hm b))
  obtain ⟨b, hb, hnd⟩ := hfin.exists_eq_pow_mul_and_not_dvd
  have hb' : valuation c H hm b = 1 := by
    refine (valuation_le_one c H hm b).eq_or_lt.resolve_right ?_
    intro h
    apply hnd
    obtain ⟨E⟩ := exists_expansion hm b
    rw [valuation_eq_size _ H hm E] at h
    rw [E.eq_sum]
    exact Finset.dvd_sum fun i hi ↦ dvd_mul_of_dvd_left
      (hsmall i ((E.le_size c hi).trans_lt h)) _
  calc
    _ = valuation c H hm (r ^ multiplicity r a * b) := congrArg _ hb
    _ = _ := by rw [map_mul, map_pow, hr, hb', mul_one]

/-- At the initial endpoint only the order of vanishing along `w = 0` matters. -/
theorem arc_zero {a : A} (ha : a ≠ 0) :
    arc H hm K hρ hρ' 0 (algebraMap A K a) = ρ ^ multiplicity w a := by
  rw [arc, fractionValuation_map]
  refine component_value H hm hρ' _ ?_ ?_ ha
  · rw [valuation_right]
    simp [arcWeights]
  intro i hi
  apply dvd_mul_of_dvd_right
  apply dvd_pow_self
  intro he
  simp [weight, arcWeights, he] at hi

/-- At the final endpoint only the order of vanishing along `u = 0` matters. -/
theorem arc_one {a : A} (ha : a ≠ 0) :
    arc H hm K hρ hρ' 1 (algebraMap A K a) = ρ ^ multiplicity u a := by
  rw [arc, fractionValuation_map]
  refine component_value H hm hρ' _ ?_ ?_ ha
  · rw [valuation_left]
    simp [arcWeights]
  intro i hi
  apply dvd_mul_of_dvd_left
  apply dvd_pow_self
  intro he
  simp [weight, arcWeights, he] at hi

/-- Units in the local ring have value one on the entire arc. -/
theorem arc_unit (t : I) {a : A} (ha : IsUnit a) :
    arc H hm K hρ hρ' t (algebraMap A K a) = 1 := by
  obtain ⟨E⟩ := exists_expansion hm a
  rw [arc, fractionValuation_map, valuation_eq_size _ H hm E,
    E.size_monomial _ H (0, 0) ha (by simp)]
  simp [weight]

/-- The interior valuations are centred at the closed point. -/
theorem arc_lt_one_iff {t : I} (ht : 0 < (t : ℝ)) (ht' : (t : ℝ) < 1) (a : A) :
    arc H hm K hρ hρ' t (algebraMap A K a) < 1 ↔ a ∈ IsLocalRing.maximalIdeal A := by
  constructor
  · intro h
    exact mem_nonunits_iff.mpr fun ha ↦ h.ne (arc_unit H hm K hρ hρ' t ha)
  intro ha
  rw [hm, Ideal.mem_span_pair] at ha
  obtain ⟨b, d, rfl⟩ := ha
  have hb (b : A) : arc H hm K hρ hρ' t (algebraMap A K b) ≤ 1 := by
    rw [arc, fractionValuation_map]
    exact valuation_le_one _ H hm b
  rw [map_add, map_mul, map_mul]
  refine lt_of_le_of_lt (map_add_le_max ..) (max_lt ?_ ?_)
  · rw [map_mul, arc_left]
    exact (mul_le_of_le_one_left zero_le (hb b)).trans_lt (NNReal.rpow_lt_one hρ' ht)
  · rw [map_mul, arc_right]
    exact (mul_le_of_le_one_left zero_le (hb d)).trans_lt
      (NNReal.rpow_lt_one hρ' (sub_pos.mpr ht'))

end SectionConjecture.Standard.NodeExpansion
