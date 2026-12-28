import SectionConjecture.LogBound.LocalSplitting.ReceiverCompact
import SectionConjecture.LogBound.LocalSplitting.ReceiverBounds

/-!
# Uniform bounds for the units on a compact family of points
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TorusExpansion

open Filter

/-- Both directions are regular on the cover. In particular, the bound
for an inverse is uniform without choosing a local logarithm. -/
theorem eventually_compact_units {D R J : Type} [TopologicalSpace D] [CommRing R] [Finite J]
    (x : D → R →+* ℂ) {P : Set D} (hP : IsCompact P)
    (hx : ∀ a, ContinuousOn (fun t => x t a) P) (e : J → R) (unit : ∀ j, IsUnit (e j)) :
    ∀ᶠ κ : ℝ in atTop, ∀ (y : R →+* ℂ), (∃ t ∈ P, y = x t) →
      ∀ j, ‖y (e j)‖ ≤ Real.exp κ ∧ ‖(y (e j))⁻¹‖ ≤ Real.exp κ := by
  have bound (a : R) : ∀ᶠ κ : ℝ in atTop, ∀ t ∈ P, ‖x t a‖ ≤ Real.exp κ := by
    obtain ⟨B, upper⟩ := hP.exists_bound_of_continuousOn (hx a)
    filter_upwards [eventually_ge_atTop B] with κ hk
    intro t ht
    exact (upper t ht).trans (hk.trans (by linarith [Real.add_one_le_exp κ]))
  filter_upwards [eventually_all.mpr (fun j => bound (e j)),
    eventually_all.mpr (fun j => bound (↑((unit j).unit⁻¹) : R))] with κ pos neg
  rintro y ⟨t, ht, rfl⟩ j
  have hu : e j * (↑((unit j).unit⁻¹) : R) = 1 := (unit j).unit.val_inv
  have eq : (x t (e j))⁻¹ = x t (↑((unit j).unit⁻¹) : R) :=
    inv_eq_of_mul_eq_one_right (by rw [← map_mul, hu, map_one])
  refine ⟨pos j t ht, ?_⟩
  rw [eq]
  exact neg j t ht


end SectionConjecture.LogBound.TorusExpansion
