import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import SectionConjecture.Standard.NodeArc
import SectionConjecture.Standard.ValuationInterpolation

/-!
# Gluing the valuation arcs at a common component

For §4, `lem:stable-edge-root`, of *The p-adic section conjecture*
(6 October 2026). A component valuation can be given on a separate
chart. To recognize it at the endpoint of a node arc it suffices to
check its normalization and its values on the units of the localization
at the generic point of that component. Invariant lifts retain this
gluing after a change of constants.
-/

namespace SectionConjecture.Standard

open scoped NNReal unitInterval

namespace NodeExpansion

variable {A K : Type*} [CommRing A] [IsDomain A] [IsLocalRing A] [IsNoetherianRing A]
    [Field K] [Algebra A K] [IsFractionRing A K] {u w : A} {ρ : ℝ≥0}
    {v : Valuation K ℝ≥0}

omit [IsLocalRing A] in
private theorem eq_of_component {r : A} (hr : Prime r)
    (hv : v (algebraMap A K r) = ρ)
    (hunit : ∀ a : A, ¬ r ∣ a → v (algebraMap A K a) = 1)
    (z : Valuation K ℝ≥0)
    (hz : ∀ a : A, a ≠ 0 → z (algebraMap A K a) = ρ ^ multiplicity r a) :
    z = v := by
  have agree (a : A) : z (algebraMap A K a) = v (algebraMap A K a) := by
    by_cases ha : a = 0
    · simp [ha]
    obtain ⟨b, hb, hnd⟩ := (FiniteMultiplicity.of_prime_left hr ha).exists_eq_pow_mul_and_not_dvd
    rw [hz a ha]
    conv_rhs => rw [hb, map_mul, map_pow, map_mul, map_pow, hv, hunit b hnd, mul_one]
  apply DFunLike.ext
  intro x
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := A) x
  rw [map_div₀, map_div₀, agree, agree]

variable (H : Parameters u w) (hm : IsLocalRing.maximalIdeal A = Ideal.span {u, w})
    (hρ : 0 < ρ) (hρ' : ρ < 1)

/-- At time zero the generic point of the right branch gives the
component valuation. Only the common smoothing parameter is normalized. -/
theorem arc_zero_eq_of_component (hv : v (algebraMap A K (u * w)) = ρ)
    (hunit : ∀ a : A, ¬ w ∣ a → v (algebraMap A K a) = 1) :
    arc H hm K hρ hρ' 0 = v := by
  rw [map_mul, map_mul, hunit u H.right_ndvd, one_mul] at hv
  exact eq_of_component H.right hv hunit _ fun _ ha => arc_zero H hm K hρ hρ' ha

/-- At time one the generic point of the left branch gives the
component valuation, with the same normalization. -/
theorem arc_one_eq_of_component (hv : v (algebraMap A K (u * w)) = ρ)
    (hunit : ∀ a : A, ¬ u ∣ a → v (algebraMap A K a) = 1) :
    arc H hm K hρ hρ' 1 = v := by
  rw [map_mul, map_mul, hunit w H.left_ndvd, mul_one] at hv
  exact eq_of_component H.left hv hunit _ fun _ ha => arc_one H hm K hρ hρ' ha

end NodeExpansion

namespace ValuationInterpolation

/-- A common normalized valuation at a vertex gives a common lifted
endpoint, even if the lifts were constructed on the edges independently. -/
theorem InvariantLift.eq_of_restrict_eq {K L : Type*} [Field K] [Field L]
    [Algebra K L] [IsGalois K L] {v v' : Valuation K ℝ≥0} {w w' : Valuation L ℝ≥0}
    (hw : InvariantLift v w) (hw' : InvariantLift v' w') (he : v = v') : w = w' := by
  subst v'
  exact DFunLike.ext _ _ fun x => (hw.normRoot_eq x).symm.trans (hw'.normRoot_eq x)

end ValuationInterpolation

end SectionConjecture.Standard
