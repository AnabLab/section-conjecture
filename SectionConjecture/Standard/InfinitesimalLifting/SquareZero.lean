import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import OAI.NumberTheory.ShaAV.Pow.Affine

/-! # Square-zero thickenings and localization -/

open AlgebraicGeometry CategoryTheory SAV.Infinitesimal

namespace SectionConjecture.Standard

variable {D D' : Type} [CommRing D] [CommRing D']

/-- A surjection whose kernel squares to zero is surjective on prime spectra. -/
theorem specMap_surjective_of_sq_eq_zero (g : D →+* D') (hg : Function.Surjective g)
    (h₂ : ∀ s t, g s = 0 → g t = 0 → s * t = 0) :
    Function.Surjective (Spec.map (CommRingCat.ofHom g)) := by
  change Function.Surjective (PrimeSpectrum.comap g)
  intro x
  change x ∈ Set.range (PrimeSpectrum.comap g)
  rw [range_comap_of_surjective _ _ hg, PrimeSpectrum.mem_zeroLocus]
  intro u hu
  exact x.isPrime.mem_of_pow_mem 2 (by rw [sq, h₂ u u hu hu]; exact zero_mem _)

/-- The localization of a square-zero thickening at `r` is a square-zero thickening. -/
theorem awayMap_mul_eq_zero (g : D →+* D') (h₂ : ∀ s t, g s = 0 → g t = 0 → s * t = 0) (r : D)
    (u v : Localization.Away r) (hu : Localization.awayMap g r u = 0)
    (hv : Localization.awayMap g r v = 0) : u * v = 0 := by
  obtain ⟨⟨x, y⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers r) u
  obtain ⟨⟨x', y'⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers r) v
  simp only [Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_mk',
    IsLocalization.mk'_eq_zero_iff] at hu hv
  obtain ⟨⟨_, k, rfl⟩, hk⟩ := hu
  obtain ⟨⟨_, j, rfl⟩, hj⟩ := hv
  rw [← IsLocalization.mk'_mul, IsLocalization.mk'_eq_zero_iff]
  refine ⟨⟨r ^ k * r ^ j, Submonoid.mul_mem _ ⟨k, rfl⟩ ⟨j, rfl⟩⟩, ?_⟩
  have := h₂ (r ^ k * x) (r ^ j * x') (by simpa using hk) (by simpa using hj)
  change r ^ k * r ^ j * (x * x') = 0
  linear_combination this

end SectionConjecture.Standard
