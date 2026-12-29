import SectionConjecture.Phase2.NodeValueGenerator
import SectionConjecture.Standard.CommonValuationApproximation
import SectionConjecture.Standard.NodeArc

/-!
# Uniqueness at irrational parameters after extension of constants

For the skeleton of §4, `lem:stable-edge-root`, of *The p-adic section
conjecture* (6 October 2026). The constants and the first parameter
determine values on the rational subfield at an irrational level. To
compare prolongations to the whole curve, approximate elements of the
original local ring before extending constants.
-/

namespace SectionConjecture.Phase2.DeepLevels

open scoped NNReal IntermediateField unitInterval
open Standard.NodeExpansion

variable {C L : Type} [Field C] [Field L] [Algebra C L]
    {O : ValuationSubring C} {ϖ : C} {v w : Valuation L ℝ≥0}

/-- Real powers satisfy the comparison definition of a level. -/
theorem isLevel_rpow {ρ : ℝ≥0} (hρ : 0 < ρ) (hρ' : ρ < 1) (x : ℝ) :
    IsLevel ρ (ρ ^ x) x := by
  intro i n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [← NNReal.rpow_natCast ρ i, ← NNReal.rpow_mul_natCast]
  exact ⟨fun h ↦ NNReal.rpow_le_rpow_of_exponent_ge hρ hρ'.le ((div_lt_iff₀ hn').mp h).le,
    fun h ↦ NNReal.rpow_le_rpow_of_exponent_ge hρ hρ'.le ((lt_div_iff₀ hn').mp h).le⟩

/-- Agreement on the constant valuation ring and on the normalizing
parameter determines real values of all constants. -/
theorem consts_eq_of_normalization (hT : HasTorsionValues O ϖ) (hϖ : ϖ⁻¹ ∉ O)
    (hv : ∀ c, v (algebraMap C L c) ≤ 1 ↔ c ∈ O)
    (hw : ∀ c, w (algebraMap C L c) ≤ 1 ↔ c ∈ O)
    (he : v (algebraMap C L ϖ) = w (algebraMap C L ϖ)) (c : C) :
    v (algebraMap C L c) = w (algebraMap C L c) := by
  by_cases hc : c = 0
  · simp [hc]
  have hϖ0 : ϖ ≠ 0 := by rintro rfl; exact hϖ (by simp)
  obtain ⟨m, hm, i, hi⟩ := hT c hc
  have e := consts_pow_eq hv hϖ0 hi
  rw [he, ← consts_pow_eq hw hϖ0 hi] at e
  exact (NNReal.pow_rpow_inv_natCast _ hm.ne').symm.trans
    ((congrArg (fun a : ℝ≥0 ↦ a ^ (m : ℝ)⁻¹) e).trans (NNReal.pow_rpow_inv_natCast _ hm.ne'))

/-- Agreement on the rational subfield at an irrational level. -/
theorem AtLevel.eq_on_adjoin {u : L} {x : ℝ} (hv : AtLevel O ϖ u x v)
    (hw : AtLevel O ϖ u x w) (hT : HasTorsionValues O ϖ) (hϖ : ϖ⁻¹ ∉ O)
    (he : v (algebraMap C L ϖ) = w (algebraMap C L ϖ))
    (hu : Transcendental C u) (heu : v u = w u) (hx : 0 < x) (hxi : Irrational x)
    (y : L) (hy : y ∈ C⟮u⟯) : v y = w y := by
  by_cases h0 : y = 0
  · simp [h0]
  obtain ⟨c, j, -, h⟩ := exists_monomial_of_mem_adjoin hT hϖ hu hx hxi hy h0
  rw [h v hv, h w hw, heu, consts_eq_of_normalization hT hϖ hv.consts hw.consts he]

variable {k K A : Type} [Field k] [Field K] [CommRing A]
    [Algebra k C] [Algebra k K] [Algebra k L] [Algebra K L]
    [IsScalarTower k K L] [IsScalarTower k C L] [Algebra A K]

/-- Approximate over the smaller constants `k`, where both prolongations
already agree. Linear combinations and fractions over `C` then exhaust
the extension. -/
theorem eq_of_node_approximation
    {u d : K} (hu : u ≠ 0) (hud : ∃ c : k, u * d = algebraMap k K c)
    (hgen : ∀ a : A, ∃ (c : k) (b e : A), algebraMap A K a =
      algebraMap k K c + u * algebraMap A K b + d * algebraMap A K e)
    (hspan : IntermediateField.adjoin C
      (Set.range ((algebraMap K L).comp (algebraMap A K))) = ⊤)
    {r : Valuation K ℝ≥0} (hA : ∀ a : A, r (algebraMap A K a) ≤ 1)
    (hu' : r u < 1) (hd' : r d < 1)
    (hv : ∀ a, v (algebraMap K L a) = r a) (hw : ∀ a, w (algebraMap K L a) = r a)
    (he : ∀ y ∈ C⟮algebraMap K L u⟯, v y = w y) : v = w := by
  let B := C⟮algebraMap K L u⟯
  have hle : k⟮u⟯ ≤ (B.restrictScalars k).comap (IsScalarTower.toAlgHom k K L) :=
    IntermediateField.adjoin_simple_le_iff.mpr
      (show algebraMap K L u ∈ B from IntermediateField.mem_adjoin_simple_self C (algebraMap K L u))
  apply Standard.valuation_eq_of_common_approximation _ B v w hspan he
  intro a ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (max_lt hu' hd')
  obtain ⟨y, hy, hy'⟩ := exists_approximation_in_adjoin hA hu hud hgen n a
  refine ⟨algebraMap K L y, hle hy, ?_⟩
  rw [RingHom.comp_apply, ← map_sub, hv, hw]
  exact ⟨hy'.trans_lt hn, hy'.trans_lt hn⟩

variable [IsDomain A] [IsLocalRing A] [IsNoetherianRing A] [IsFractionRing A K]
    {u d : A} {ρ : ℝ≥0}

/-- At an irrational interior parameter there is at most one prolongation
of the arc valuation to the compositum with the algebraic constants that
induces the specified valuation ring on those constants. -/
theorem arc_prolongation_unique (H : Parameters u d)
    (hm : IsLocalRing.maximalIdeal A = Ideal.span {u, d}) (hρ : 0 < ρ) (hρ' : ρ < 1)
    {δ : k} (hδ : algebraMap A K (u * d) = algebraMap k K δ)
    (hT : HasTorsionValues O (algebraMap k C δ)) (hδ' : (algebraMap k C δ)⁻¹ ∉ O)
    (hgen : ∀ a : A, ∃ (c : k) (b e : A), algebraMap A K a =
      algebraMap k K c + algebraMap A K u * algebraMap A K b +
        algebraMap A K d * algebraMap A K e)
    (hspan : IntermediateField.adjoin C
      (Set.range ((algebraMap K L).comp (algebraMap A K))) = ⊤)
    (hu : Transcendental C (algebraMap K L (algebraMap A K u)))
    {t : I} (hti : Irrational (t : ℝ))
    (hv : ∀ a, v (algebraMap K L a) = arc H hm K hρ hρ' t a)
    (hw : ∀ a, w (algebraMap K L a) = arc H hm K hρ hρ' t a)
    (hvC : ∀ c, v (algebraMap C L c) ≤ 1 ↔ c ∈ O)
    (hwC : ∀ c, w (algebraMap C L c) ≤ 1 ↔ c ∈ O) : v = w := by
  have ht := lt_of_le_of_ne t.property.1 hti.ne_zero.symm
  have ht' := lt_of_le_of_ne t.property.2 hti.ne_one
  have hδL : algebraMap C L (algebraMap k C δ) =
      algebraMap K L (algebraMap A K (u * d)) := by
    rw [hδ, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  have hvδ : v (algebraMap C L (algebraMap k C δ)) = ρ := by rw [hδL, hv, arc_mul]
  have hwδ : w (algebraMap C L (algebraMap k C δ)) = ρ := by rw [hδL, hw, arc_mul]
  have hu0 : algebraMap A K u ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr H.left.ne_zero
  refine eq_of_node_approximation hu0 (d := algebraMap A K d) ⟨δ, by rwa [← map_mul]⟩
    hgen hspan ?_ ?_ ?_ hv hw ?_
  · intro a
    rw [arc, fractionValuation_map]
    exact valuation_le_one _ H hm a
  · rw [arc_left]
    exact NNReal.rpow_lt_one hρ' ht
  · rw [arc_right]
    exact NNReal.rpow_lt_one hρ' (sub_pos.mpr ht')
  refine AtLevel.eq_on_adjoin ⟨hvC, ?_⟩ ⟨hwC, ?_⟩ hT hδ' (hvδ.trans hwδ.symm) hu
    (by rw [hv, hw]) ht hti
  · rw [hvδ, hv, arc_left]
    exact isLevel_rpow hρ hρ' _
  · rw [hwδ, hw, arc_left]
    exact isLevel_rpow hρ hρ' _

end SectionConjecture.Phase2.DeepLevels
