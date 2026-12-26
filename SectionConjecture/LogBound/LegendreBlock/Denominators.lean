import SectionConjecture.LogBound.LegendreBlock.Spread
import SectionConjecture.LogBound.MarkedCharts.MovingSections

/-!
# Moving the Legendre denominators

Shrink once around the entire zero section. The elements inverted
are already units on the spread because they multiply the corresponding
punctures to 2. The points over the zero section are all retained.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LegendreBlock.Sections

noncomputable section

open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
open Polynomial

variable {R B : Type} [CommRing R] [CommRing B] {h : ℕ}
    {C : PuncturedLineData B} {y : Fin h → B}

def factor (Y : Fin h → R) (p : Index h) := 2 - (p.2.val + 1 : ℕ) * Y p.1

theorem factor_unit (d : Holes C y) (p : Index h) : IsUnit (factor y p) := by
  have ht : IsUnit (2 : B) := by simpa using C.sep 2 d.pos 0 d.cusp d.two
  obtain ⟨z,_,_,_,hz⟩ := d.moving p.1 (p.2.val + 1) (by omega)
  rw [← hz] at ht
  exact isUnit_of_mul_isUnit_left ht

def product (Y : Fin h → R) := ∏ p, factor Y p

variable (q : R →+* B) (Y : Fin h → R) (eq : ∀ i, q (Y i) = y i)

include eq in
theorem map_factor (p : Index h) : q (factor Y p) = factor y p := by
  rw [factor, map_sub, map_mul, map_ofNat, map_natCast, eq, factor]

include eq in
theorem map_product (d : Holes C y) : IsUnit (q (product Y)) := by
  rw [product, map_prod, IsUnit.prod_iff]
  intro p _
  rw [map_factor q Y eq]
  exact factor_unit d p

abbrev Ring (Y : Fin h → R) := Localization.Away (product Y)

abbrev inc (Y : Fin h → R) := algebraMap R (Ring Y)

def read (d : Holes C y) (eq : ∀ i, q (Y i) = y i) : Ring Y →+* B :=
  IsLocalization.Away.lift (product Y) (map_product q Y eq d)

theorem read_inc (d : Holes C y) (z : R) : read q Y d eq (inc Y z) = q z :=
  IsLocalization.Away.lift_eq _ _ z

theorem etale {ψ : B[X] →+* R} (hψ : ψ.Etale) : ((inc Y).comp ψ).Etale :=
  RingHom.Etale.stableUnderComposition _ _ hψ
    (RingHom.etale_algebraMap.mpr (Algebra.Etale.of_isLocalizationAway (product Y)))

theorem zero (d : Holes C y) {ψ : B[X] →+* R} (hψ : q.comp ψ = evalRingHom 0) :
    (read q Y d eq).comp ((inc Y).comp ψ) = evalRingHom 0 :=
  RingHom.ext fun z => (read_inc q Y eq d (ψ z)).trans (RingHom.congr_fun hψ z)

theorem exists_poles :
    ∃ z : Index h → Ring Y, ∀ p, factor (inc Y ∘ Y) p * z p = 2 := by
  have hu : IsUnit (inc Y (∏ p, factor Y p)) :=
    IsLocalization.Away.algebraMap_isUnit (product Y)
  rw [map_prod, IsUnit.prod_iff] at hu
  have h (p : Index h) : IsUnit (factor (inc Y ∘ Y) p) := by
    rw [← map_factor (inc Y) Y (y := inc Y ∘ Y) (fun _ => rfl)]
    exact hu p (Finset.mem_univ p)
  refine ⟨fun p => ↑(h p).unit⁻¹ * 2, fun p => ?_⟩
  rw [← mul_assoc, Units.mul_inv_of_eq (h p).unit_spec, one_mul]

end
end SectionConjecture.LogBound.LegendreBlock.Sections
