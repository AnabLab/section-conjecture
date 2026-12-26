import SectionConjecture.LogBound.InverseChart.Tangent

/-!
# Quadratic recursions in the original coordinate ring

Trperiod 779–795. Subtract the explicit linear combination of
the selected parameters. The remainder is in the square of the
augmentation ideal before taking series or evaluating any point.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.InverseChart.Parameters

noncomputable section

variable {k R σ : Type} [Field k] [CommRing R] [Algebra k R]
  {q : R →ₐ[k] k} {u : σ → R} (b : Parameters q u)

/-- The actual regular parameter, centred at the origin. -/
def coord (j : b.J) : R := (diff q (u (b.index j))).val

@[simp] theorem coord_zero (j : b.J) : q (b.coord j) = 0 :=
  (diff q (u (b.index j))).property

theorem linear_coord (j : b.J) : linear q (b.coord j) = b.basis j := by
  rw [coord, diff_val, map_sub, linear_base, sub_zero, b.selected]

/-- Matrix of linear terms relative to the selected coordinates. -/
def slope (a : R) (j : b.J) : k := b.basis.repr (linear q a) j

/-- Remainder after removing the constant and linear terms. -/
def rest (a : R) : R := a - algebraMap k R (q a) - ∑ j, b.slope a j • b.coord j

theorem rest_mem (a : R) : b.rest a ∈ aug q ^ 2 := by
  have hr : q (b.rest a) = 0 := by simp [rest]
  have h : linear q (b.rest a) = 0 := by
    rw [rest, map_sub, map_sub, linear_base, sub_zero, map_sum]
    simp only [map_smul, linear_coord, slope]
    exact sub_eq_zero.mpr (b.basis.sum_repr _).symm
  have hh := ((aug q).toCotangent_eq_zero (diff q (b.rest a))).mp h
  rwa [diff_val, hr, map_zero, sub_zero] at hh

theorem decompose (a : R) :
    a = algebraMap k R (q a) + (∑ j, b.slope a j • b.coord j) + b.rest a := by
  unfold rest
  abel

end
end SectionConjecture.LogBound.InverseChart.Parameters
