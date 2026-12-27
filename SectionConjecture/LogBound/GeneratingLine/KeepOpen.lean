import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.Localization.Away.Basic

/-! Restrict a base to a principal open containing a prescribed point. -/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine

/-- Invert a function nonzero at the reference point by an étale
restriction, retaining both the point and integrality. -/
theorem keep_open {R : Type} [CommRing R] [IsDomain R] (π : R →+* ℂ) (r : R)
    (hr : π r ≠ 0) :
    ∃ (S : Type) (_ : CommRing S) (_ : IsDomain S) (j : R →+* S) (s : S →+* ℂ),
      j.Etale ∧ s.comp j = π ∧ IsUnit (j r) := by
  have h : r ≠ 0 := fun he => hr (he ▸ π.map_zero)
  have hu : IsUnit (π r) := isUnit_iff_ne_zero.mpr hr
  refine ⟨Localization.Away r, inferInstance, Localization.Away.isDomain h,
    algebraMap R _, IsLocalization.Away.lift r hu,
    RingHom.etale_algebraMap.mpr (Algebra.Etale.of_isLocalizationAway r),
    ?_, IsLocalization.Away.algebraMap_isUnit r⟩
  exact RingHom.ext (IsLocalization.Away.lift_eq r hu)

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine
