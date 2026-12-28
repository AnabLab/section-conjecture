import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Common principal opens in the original base

Addendum, Proposition "The moving system" (M3). Sums combine parallel
shrinks of the base, and an image may require a further localization
over the open already chosen for its input. Both operations leave one
nonempty principal open over the original domain.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.NodeFrame

variable {R : Type} [CommRing R] [IsDomain R]

/-- Restrict two principal opens to their intersection. -/
theorem common_open {x y : R} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ z : R, z ≠ 0 ∧
      (∃ τ : Localization.Away x →+* Localization.Away z,
        τ.comp (algebraMap R (Localization.Away x)) = algebraMap R (Localization.Away z)) ∧
      (∃ τ : Localization.Away y →+* Localization.Away z,
        τ.comp (algebraMap R (Localization.Away y)) = algebraMap R (Localization.Away z)) := by
  refine ⟨x * y, mul_ne_zero hx hy, ⟨IsLocalization.Away.awayToAwayRight x y, ?_⟩,
    ⟨IsLocalization.Away.awayToAwayLeft y x, ?_⟩⟩
  · exact RingHom.ext (IsLocalization.Away.awayToAwayRight_eq x y)
  · exact RingHom.ext (IsLocalization.Away.awayToAwayLeft_eq y x)

/-- Invert a further nonzero function on a principal open by clearing its
denominator and inverting the numerator together with the first divisor. -/
theorem nested_open {x : R} (hx : x ≠ 0) {y : Localization.Away x} (hy : y ≠ 0) :
    ∃ z : R, z ≠ 0 ∧ ∃ τ : Localization.Away y →+* Localization.Away z,
      τ.comp ((algebraMap (Localization.Away x) (Localization.Away y)).comp
        (algebraMap R (Localization.Away x))) = algebraMap R (Localization.Away z) := by
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj x y
  have ha0 : a ≠ 0 := by
    intro h
    have u : IsUnit (algebraMap R (Localization.Away x) x ^ n) :=
      IsLocalization.Away.algebraMap_pow_isUnit x n
    apply hy
    rw [← u.mul_left_inj, ha, h, map_zero, zero_mul]
  obtain ⟨z, hz, ⟨f, hf⟩, ⟨g, hg⟩⟩ := common_open hx ha0
  have hu : IsUnit (f y) := by
    have e : f (algebraMap R (Localization.Away x) a) =
        g (algebraMap R (Localization.Away a) a) := DFunLike.congr_fun (hf.trans hg.symm) a
    rw [← ha, map_mul] at e
    apply isUnit_of_mul_isUnit_left (y := f (algebraMap R (Localization.Away x) x ^ n))
    rw [e]
    exact (IsLocalization.Away.algebraMap_isUnit a).map g
  refine ⟨z, hz, IsLocalization.Away.lift y hu, ?_⟩
  rw [← RingHom.comp_assoc, IsLocalization.Away.lift_comp, hf]

end SectionConjecture.LogBound.SeedEstimates.NodeFrame
