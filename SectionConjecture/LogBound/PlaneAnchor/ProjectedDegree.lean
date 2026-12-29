import SectionConjecture.LogBound.PlaneAnchor.DirectionTest
import SectionConjecture.LogBound.PlaneAnchor.BranchOrder
import SectionConjecture.LogBound.PlaneAnchor.InfinityCut
import OAI.AlgebraicGeometry.PlaneCurves.Forms

/-!
# Degree of the branch polynomial of the affine projection

On changing abscissa from x to 1/x the ordinate is multiplied by 1/x.
The simple intersection at infinity determines the top degree without
any hypothesis on the multiplicities in finite fibres.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Comb

open Polynomial
open scoped Polynomial.Bivariate

private def reverseSlice (G : MvPolynomial (Fin 3) ℂ) : ℂ[X][Y] :=
  MvPolynomial.eval₂ (C.comp C) ![Y, C X, 1] G

private theorem reverse_at (G : MvPolynomial (Fin 3) ℂ) (t : ℂ) :
    (reverseSlice G).map (evalRingHom t) =
      MvPolynomial.eval₂ C ![X, C t, 1] G := by
  let f := mapRingHom (evalRingHom t)
  change f _ = _
  unfold reverseSlice
  rw [MvPolynomial.eval₂_comp_left]
  have hf : f.comp (C.comp C) = C := by ext; simp [f]
  have hv : f ∘ ![Y, C X, 1] = ![X, C t, 1] := by
    funext i
    fin_cases i <;> simp [f]
  rw [hf, hv]

private theorem reverse_eval (G : MvPolynomial (Fin 3) ℂ) (t y : ℂ) :
    ((reverseSlice G).map (evalRingHom t)).eval y = MvPolynomial.eval ![y, t, 1] G := by
  rw [reverse_at]
  change evalRingHom y _ = _
  rw [MvPolynomial.eval₂_comp_left]
  have hf : (evalRingHom y).comp C = RingHom.id ℂ := by ext; simp
  have hv : (evalRingHom y) ∘ ![X, C t, 1] = ![y, t, 1] := by
    funext i
    fin_cases i <;> simp
  rw [hf, hv]
  rfl

/-- The same degree works for every transverse specialization of the equation. -/
theorem projected_degree {d : ℕ} (hd : 3 ≤ d) (G : MvPolynomial (Fin 3) ℂ)
    (hom : G.IsHomogeneous d) (lead : MvPolynomial.eval ![1, 0, 0] G ≠ 0)
    (inf : ∀ y : ℂ, MvPolynomial.eval ![y, 0, 1] G = 0 →
      MvPolynomial.eval ![y, 0, 1] (MvPolynomial.pderiv 0 G) ≠ 0)
    (P : ℂ[X][Y]) (full : ∀ x : ℂ, (P.map (evalRingHom x)).natDegree = d)
    (read : ∀ x y : ℂ, (P.map (evalRingHom x)).eval y =
      MvPolynomial.eval ![y, 1, x] G) :
    (ramification d P).natDegree = d * (d - 1) := by
  apply reciprocal_order _ (ramification d (reverseSlice G))
  · have h := (PlaneEquation.infinity_cut hd G hom).mpr ⟨lead, inf⟩
    change evalRingHom 0 _ ≠ 0
    rw [← ramification_map, reverse_at, map_zero]
    exact (mul_ne_zero_iff.mp h).2
  intro t ht
  change evalRingHom t _ = t ^ _ * evalRingHom t⁻¹ _
  rw [← ramification_map, ← ramification_map]
  apply scaled_branch (by omega) _ _ (full t⁻¹) t ht
  intro y
  rw [reverse_eval, read, ← OAI.Nagata.W16.homogeneous_eval_scale hom]
  congr 2
  funext i
  fin_cases i <;> simp [ht]

end SectionConjecture.LogBound.PlaneAnchor.Comb
