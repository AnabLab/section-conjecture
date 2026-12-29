import SectionConjecture.LogBound.PlaneAnchor.FermatAvoid
import SectionConjecture.LogBound.PlaneAnchor.FermatPartials
import SectionConjecture.LogBound.PlaneAnchor.FormOpen
import SectionConjecture.LogBound.PlaneAnchor.MinorFunctional
import SectionConjecture.LogBound.PlaneAnchor.MinorRelations
import SectionConjecture.LogBound.PlaneAnchor.PlaneRecurrence

/-!
# The same smooth open contains the access path and the meridian

The actual coefficients used in the vertical span must stay in the open
defined by the chosen minor. Smoothness alone does not provide that
implication for an arbitrary minor.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.PlaneAnchor.PlaneEquation

open MvPolynomial OAI.AlgebraicGeometry.ZilberPink

variable {d : ℕ} {E : IntermediateField ℚ ℂ}

/-- The three partials on the Fermat deformation rule out every nonzero
functional annihilating the chosen columns. -/
theorem deformation_det (hd : 3 ≤ d) (a t : ℂ)
    (avoid : ∀ x y : ℂ, x ^ (d - 1) = a ^ (d - 1) → y ^ (d - 1) = a ^ (d - 1) →
      2 * ((d : ℂ) - 1) * a ^ d - t ≠ ((d : ℂ) - 1) * a ^ (d - 1) * (x + y)) :
    (matrix d (deformation d a t)).det ≠ 0 := by
  intro h
  obtain ⟨L, hL, i, j, hij, ne⟩ := minor_functional _ h
  obtain ⟨_, hx, hy, hz⟩ := deformation_partials hd a t
  obtain ⟨px, py, pz⟩ := minor_relations hd _ _ _ _ hx hy hz L hL
  exact ne (plane_recurrence (k := d - 1) (N := bound d) (by omega)
    (by unfold bound; omega) _ _ _ avoid
    (fun i j => L (X 2 ^ i * X 0 ^ j * X 1 ^ (bound d - (i + j)))) px py pz i j hij)

/-- For each deformation, a positive access segment and every sufficiently
small circle about zero stay in the same principal open. -/
theorem deformation_good (A : Plain E (Terms d)) (ht : A.poly = test d E)
    (hd : 3 ≤ d) {a : ℂ} (ha : (a ^ d).im = 0) (hn : (a ^ d).re ≤ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℂ, t ≠ 0 → (0 ≤ t.re ∨ ‖t‖ ≤ ε) →
      (fun m : Terms d => (deformation d a t).coeff m.val) ∈ A.good := by
  obtain ⟨ε, hε, h⟩ := Fermat.exists_avoid hd ha hn
  refine ⟨ε, hε, fun t h0 ht' => ?_⟩
  change aeval _ A.poly ≠ (0 : ℂ)
  rw [ht, test_coeff E (deformation_partials hd a t).1]
  exact deformation_det hd a t (h t h0 ht')

end SectionConjecture.LogBound.PlaneAnchor.PlaneEquation
