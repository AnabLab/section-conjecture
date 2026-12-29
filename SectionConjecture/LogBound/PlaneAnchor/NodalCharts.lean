import SectionConjecture.LogBound.PlaneAnchor.PlaneCharts
import SectionConjecture.LogBound.PlaneAnchor.TangentFactors

/-!
# Compatible holomorphic charts for a moving node

The ordering of the branches is fixed by one square root at the original
node. Use that same value to choose the analytic root in every direction.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node.Pencil

/-- The ordered pair of linear factors with coefficients evaluated at the current point. -/
def axes (r A B C : ℂ) (z : ℂ × ℂ) : ℂ × ℂ :=
  let R := branchRoot r (B ^ 2 - 4 * A * C)
  (z.2 + (B + R) / (2 * C) * z.1, C * z.2 + (B - R) / 2 * z.1)

variable {S G : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ S] [FiniteDimensional ℂ G]
  {F : Pencil S G} {p : S} {a : S → ℂ × ℂ}

/-- An ordinary double point with nonzero first perturbation admits compatible
coordinates over every point of the space of higher perturbations. -/
theorem Nodal.charts (D : F.Nodal p a) : Nonempty (Charts F p a) := by
  let C := fun g => Classical.choice (D.centre_at g)
  obtain ⟨r, hr, hd⟩ := D.common_root C
  refine D.charts_of_factors C (axes r) (fun g => ?_)
  have ht := (C g).translate_analytic D
  obtain ⟨hu, hv, hprod, hJ⟩ := tangent_factors (analyticAt_qa ht) (analyticAt_qb ht)
    (analyticAt_qc ht) ((C g).discriminant D).1 hr (hd g)
  exact ⟨hu.prod hv, by intros; simp [axes],
    fibre_injective hu hv (ne_of_eq_of_ne hJ hr), hprod⟩

end SectionConjecture.LogBound.PlaneAnchor.Node.Pencil
