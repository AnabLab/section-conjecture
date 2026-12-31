import SectionConjecture.Phase2.NodeArcUniqueness
import SectionConjecture.Standard.StableExtension
import SectionConjecture.Standard.ValuationProlongation

/-!
# Extending a node arc after change of constants

For §4, `lem:stable-edge-root`, of *The p-adic section conjecture*
(6 October 2026). Henselianity fixes the valuation ring of the extended
constants. At an irrational parameter this forces uniqueness on the
whole function field. Interpolation then supplies a continuous arc on
the closed interval with the same real values on constants throughout.
-/

namespace SectionConjecture.Phase2.DeepLevels

open scoped NNReal unitInterval
open Standard.NodeExpansion

private theorem dense_irrational_parameter : Dense {t : I | Irrational (t : ℝ)} := by
  apply dense_of_exists_between
  intro a b hab
  obtain ⟨x, hx, ha, hb⟩ := exists_irrational_btwn (show (a : ℝ) < (b : ℝ) from hab)
  exact ⟨⟨x, a.property.1.trans ha.le, hb.le.trans b.property.2⟩, hx, ha, hb⟩

variable {k C K L : Type} [Field k] [Field C] [Field K] [Field L]
    [Algebra k C] [Algebra.IsAlgebraic k C] [Algebra k L] [Algebra C L]
    [IsScalarTower k C L] {O : ValuationSubring C} {V : ValuationSubring k}
    [HenselianLocalRing V]

/-- A valuation above the base ring induces the given valuation ring
on the algebraic constants. -/
theorem consts_of_henselian_prolongation (hO : O.comap (algebraMap k C) = V)
    {v : Valuation L ℝ≥0} (hv : ∀ a, v (algebraMap k L a) ≤ 1 ↔ a ∈ V) (c : C) :
    v (algebraMap C L c) ≤ 1 ↔ c ∈ O := by
  have he : (v.comap (algebraMap C L)).valuationSubring = O := by
    refine Standard.eq_of_comap_eq_of_henselian (V := V) ?_ hO
    ext a
    rw [ValuationSubring.mem_comap, Valuation.mem_valuationSubring_iff,
      Valuation.comap_apply, ← IsScalarTower.algebraMap_apply k C L]
    exact hv a
  rw [← he, Valuation.mem_valuationSubring_iff, Valuation.comap_apply]

variable {A : Type} [CommRing A] [IsDomain A] [IsLocalRing A] [IsNoetherianRing A]
    [Algebra A K] [IsFractionRing A K] [Algebra k K] [Algebra K L]
    [IsScalarTower k K L] [IsGalois K L] {u d : A} {ρ : ℝ≥0}

/-- The arc on the fraction field lifts to a continuous injective arc
on the Galois extension. Every point induces the original normalized
valuation on the extended constants, including at both endpoints. -/
theorem exists_continuous_prolongation (H : Parameters u d)
    (hm : IsLocalRing.maximalIdeal A = Ideal.span {u, d}) (hρ : 0 < ρ) (hρ' : ρ < 1)
    {δ : k} (hδ : algebraMap A K (u * d) = algebraMap k K δ)
    (hT : HasTorsionValues O (algebraMap k C δ)) (hδ' : (algebraMap k C δ)⁻¹ ∉ O)
    (hgen : ∀ a : A, ∃ (c : k) (b e : A), algebraMap A K a =
      algebraMap k K c + algebraMap A K u * algebraMap A K b +
        algebraMap A K d * algebraMap A K e)
    (hspan : IntermediateField.adjoin C
      (Set.range ((algebraMap K L).comp (algebraMap A K))) = ⊤)
    (hu : Transcendental C (algebraMap K L (algebraMap A K u)))
    (hO : O.comap (algebraMap k C) = V)
    (hbase : ∀ t a, arc H hm K hρ hρ' t (algebraMap k K a) ≤ 1 ↔ a ∈ V) :
    ∃ v : I → Valuation L ℝ≥0,
      (∀ t, Standard.ValuationInterpolation.InvariantLift (arc H hm K hρ hρ' t) (v t)) ∧
      (∀ x, Continuous fun t ↦ v t x) ∧ Function.Injective v ∧
      (∀ t c, v t (algebraMap C L c) ≤ 1 ↔ c ∈ O) ∧
      (∀ t, v t (algebraMap C L (algebraMap k C δ)) = ρ) ∧
      ∀ t s c, v t (algebraMap C L c) = v s (algebraMap C L c) := by
  have consts (t : I) (w : Valuation L ℝ≥0)
      (hw : ∀ a, w (algebraMap K L a) = arc H hm K hρ hρ' t a) :
      ∀ c, w (algebraMap C L c) ≤ 1 ↔ c ∈ O := by
    apply consts_of_henselian_prolongation hO
    intro a
    rw [IsScalarTower.algebraMap_apply k K L, hw]
    exact hbase t a
  have hn (t : I) (_ : Irrational (t : ℝ)) :
      ∃ x, 1 < arc H hm K hρ hρ' t x := by
    refine ⟨(algebraMap A K (u * d))⁻¹, ?_⟩
    rw [map_inv₀, arc_mul]
    exact (one_lt_inv₀ hρ).mpr hρ'
  have unique (t : I) (ht : Irrational (t : ℝ)) (w w' : Valuation L ℝ≥0)
      (hw : ∀ a, w (algebraMap K L a) = arc H hm K hρ hρ' t a)
      (hw' : ∀ a, w' (algebraMap K L a) = arc H hm K hρ hρ' t a) : w = w' :=
    arc_prolongation_unique H hm hρ hρ' hδ hT hδ' hgen hspan hu ht hw hw'
      (consts t w hw) (consts t w' hw')
  obtain ⟨v, hv, hc, hi⟩ := Standard.ValuationInterpolation.exists_continuous_prolongation
    L (arc H hm K hρ hρ') (continuous_arc H hm K hρ hρ')
    dense_irrational_parameter hn unique
  have hvC (t : I) := consts t (v t) (hv t).restrict
  have hvδ (t : I) : v t (algebraMap C L (algebraMap k C δ)) = ρ := by
    rw [← IsScalarTower.algebraMap_apply k C L, IsScalarTower.algebraMap_apply k K L,
      (hv t).restrict, ← hδ, arc_mul]
  exact ⟨v, hv, hc, hi (arc_injective H hm K hρ hρ'), hvC, hvδ, fun t s ↦
    consts_eq_of_normalization hT hδ' (hvC t) (hvC s) ((hvδ t).trans (hvδ s).symm)⟩

end SectionConjecture.Phase2.DeepLevels
