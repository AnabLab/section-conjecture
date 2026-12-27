import SectionConjecture.LogBound.RegularForms.Germs
import SectionConjecture.Foundations.MvPowerSeriesPoincare

/-!
# Regularity of a value and its first derivative

Trperiod 779–815. Retain a partial derivative before restricting
the arguments of the addition law. The product rule lets us divide
by every denominator that is a unit on the disk.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.RegularForms

noncomputable section

open MvPowerSeries

variable {k R J T : Type} [Field k] [CommRing R] [Algebra k R]
  (q : R →ₐ[k] k) (f : R →ₐ[k] MvPowerSeries J k)
  (φ : MvPowerSeries T k →ₐ[k] MvPowerSeries J k) (i : T)

/-- Functions whose restriction and whose restricted partial
derivative both come from the local ring. -/
def firstOrder : Subalgebra k (MvPowerSeries T k) where
  carrier := {x | φ x ∈ germs q f ∧ φ (pderiv i x) ∈ germs q f}
  algebraMap_mem' a := by
    refine ⟨by rw [φ.commutes]; exact (germs q f).algebraMap_mem a, ?_⟩
    rw [Derivation.map_algebraMap, map_zero]
    exact zero_mem _
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    rw [Set.mem_ofPred_eq, map_add, map_add, map_add]
    exact ⟨add_mem hx hy, add_mem hx' hy'⟩
  mul_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    rw [Set.mem_ofPred_eq, map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add,
      map_mul, map_mul]
    exact ⟨mul_mem hx hy, add_mem (mul_mem hx hy') (mul_mem hy hx')⟩

variable {q f φ i}

theorem divide_firstOrder (hf : ∀ a, constantCoeff (f a) = q a)
    {x y : MvPowerSeries T k} (hx : x ∈ firstOrder q f φ i)
    (hu : IsUnit x) (hxy : x * y ∈ firstOrder q f φ i) : y ∈ firstOrder q f φ i := by
  obtain ⟨ha, ha'⟩ := hx
  obtain ⟨hb, hb'⟩ := hxy
  have hy := divide hf ha hb (hu.map φ) (map_mul φ x y).symm
  refine ⟨hy, divide hf ha (sub_mem hb' (mul_mem hy ha')) (hu.map φ) ?_⟩
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
    add_sub_cancel_right]

theorem variable_mem (i j : T) (h : φ (X j) ∈ germs q f) :
    X j ∈ firstOrder q f φ i := by
  refine ⟨h, ?_⟩
  by_cases hj : j = i
  · rw [hj, pderiv_X_self, map_one]; exact one_mem _
  · rw [pderiv_X_of_ne hj, map_zero]; exact zero_mem _

end
end SectionConjecture.LogBound.RegularForms
