import SectionConjecture.LogBound.InverseChart.LinearLift
import SectionConjecture.LogBound.InverseChart.Invert

/-!
# Existence of the formal inverse chart at the origin

Trperiod 779–795. Straighten the map obtained by formal smoothness.
The chosen differences then map to the variables exactly.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.InverseChart.Parameters

noncomputable section

open MvPowerSeries

variable {k R σ : Type} [Field k] [CommRing R] [Algebra k R]
  {q : R →ₐ[k] k} {u : σ → R} (b : Parameters q u)

/-- Centred formal coordinates with the specified parameters. -/
structure IsInverse (f : R →ₐ[k] b.Series) : Prop where
  origin : ∀ r, constantCoeff (f r) = q r
  parameter : ∀ i, f (diff q (u (b.index i))).val = X i

theorem exists_inverse [Algebra.FormallySmooth k R] :
    ∃ f : R →ₐ[k] b.Series, b.IsInverse f := by
  obtain ⟨g, hg⟩ := b.lift
  have hg₀ (r : R) : constantCoeff (g r) = q r := by
    have hr := order_square (hg r)
    have h := one_le_order_iff_constCoeff_eq_zero.mp
      ((show 1 ≤ (2 : ℕ∞) by decide).trans hr)
    rwa [map_sub, map_add, constantCoeff_C, zero_of_mem_vars (b.tangent_mem r), add_zero,
      sub_eq_zero] at h
  let a (i : b.J) := g (diff q (u (b.index i))).val
  have ha (i : b.J) : 2 ≤ (a i - X i).order := by
    have hi := order_square (hg (u (b.index i)))
    rw [b.tangent_index, ← sub_sub] at hi
    unfold a
    rw [diff_val, map_sub, AlgHom.commutes]
    exact hi
  obtain ⟨x, hx, h⟩ := revert_series a ha
  refine ⟨(substAlgHom (hasSubst_of_constantCoeff_zero hx)).comp g, ?_, ?_⟩
  · intro r
    rw [AlgHom.comp_apply, substAlgHom_apply]
    exact (closed_point hx (g r)).trans (hg₀ r)
  · intro i; rw [AlgHom.comp_apply, substAlgHom_apply]; exact h i

end
end SectionConjecture.LogBound.InverseChart.Parameters
