import SectionConjecture.LogBound.PlaneAnchor.ProjectedDegree
import SectionConjecture.LogBound.PlaneAnchor.VerticalDegree
import SectionConjecture.LogBound.PlaneAnchor.ShearInfinity

/-!
# Both degrees in a projective direction

The branch order is independent of the chosen slope when the projection
centre misses the curve. The abscissa test and the lifted meridians
use the original affine equation with this same shear.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Comb

open Polynomial
open scoped Polynomial.Bivariate

private theorem outer_degree {d : ℕ} (P : ℂ[X][Y])
    (h : ∀ a : ℂ, (P.map (evalRingHom a)).natDegree = d) : P.natDegree = d := by
  apply le_antisymm
  · refine natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
    apply Polynomial.funext
    intro a
    have e := coeff_eq_zero_of_natDegree_lt ((h a).trans_lt hj)
    rw [coeff_map] at e
    rw [eval_zero]
    exact e
  · exact (h 0).symm.trans_le natDegree_map_le

open MvPolynomial in
private theorem move_plane {d : ℕ} {G : MvPolynomial (Fin 3) ℂ}
    (hom : G.IsHomogeneous d) (s : ℂ) :
    let B : MvPolynomial (Fin 3) ℂ := MvPolynomial.eval₂ MvPolynomial.C
      ![MvPolynomial.X 0, MvPolynomial.X 1,
        MvPolynomial.X 2 - MvPolynomial.C s * MvPolynomial.X 0] G
    B.IsHomogeneous d ∧ ∀ v, MvPolynomial.eval v B =
      MvPolynomial.eval ![v 0, v 1, v 2 - s * v 0] G := by
  let z : Fin 3 → MvPolynomial (Fin 3) ℂ := ![MvPolynomial.X 0, MvPolynomial.X 1,
    MvPolynomial.X 2 - MvPolynomial.C s * MvPolynomial.X 0]
  have hl (i : Fin 3) : (z i).IsHomogeneous 1 := by
    fin_cases i
    · exact isHomogeneous_X _ _
    · exact isHomogeneous_X _ _
    · exact (isHomogeneous_X _ _).sub (isHomogeneous_C_mul_X _ _)
  refine ⟨by simpa only [one_mul] using
    hom.eval₂ MvPolynomial.C z (fun r => isHomogeneous_C (Fin 3) r) hl, ?_⟩
  intro v
  have hc : (MvPolynomial.eval v).comp MvPolynomial.C = RingHom.id ℂ := by ext; simp
  have hv : MvPolynomial.eval v ∘ z = ![v 0, v 1, v 2 - s * v 0] := by
    funext i
    fin_cases i <;> simp [z]
  change MvPolynomial.eval v (MvPolynomial.eval₂ MvPolynomial.C z G) = _
  rw [MvPolynomial.eval₂_comp_left, hc, hv]
  rfl

/-- This calculation supplies the degrees needed to specialize both resultants. -/
theorem slope_geometry {d : ℕ} (hd : 3 ≤ d) (G : MvPolynomial (Fin 3) ℂ)
    (hom : G.IsHomogeneous d) (lead : MvPolynomial.eval ![1, 0, 0] G ≠ 0)
    (inf : ∀ y : ℂ, MvPolynomial.eval ![y, 0, 1] G = 0 →
      MvPolynomial.eval ![y, 0, 1] (MvPolynomial.pderiv 0 G) ≠ 0)
    (F : MvPolynomial (Fin 2) ℂ)
    (aff : ∀ x y : ℂ, MvPolynomial.eval ![x, y] F = MvPolynomial.eval ![y, 1, x] G)
    (s : ℂ) (hs : MvPolynomial.eval ![1, 0, -s] G ≠ 0) :
    let l := MvPolynomial.eval ![1, 0, -s] G
    let P := shear s F
    P.natDegree = d ∧ (ramification d P).natDegree = d * (d - 1) ∧
      ∀ a : ℂ, (P.map (evalRingHom a)).natDegree = d ∧
        (C l⁻¹ * P.map (evalRingHom a)).Monic := by
  intro l P
  let B : MvPolynomial (Fin 3) ℂ := MvPolynomial.eval₂ MvPolynomial.C
    ![MvPolynomial.X 0, MvPolynomial.X 1,
      MvPolynomial.X 2 - MvPolynomial.C s * MvPolynomial.X 0] G
  obtain ⟨hb, read⟩ := move_plane hom s
  obtain ⟨lb, ib⟩ := shear_infinity G hom lead inf s hs
  have eq : MvPolynomial.eval ![1, 0, 0] B = l := by
    simpa [l] using read ![1, 0, 0]
  have hv (a y : ℂ) :
      (P.map (evalRingHom a)).eval y = MvPolynomial.eval ![y, 1, a] B := by
    rw [read, eval_shear, aff]
    rfl
  have mono (a : ℂ) : (P.map (evalRingHom a)).natDegree = d ∧
      (C l⁻¹ * P.map (evalRingHom a)).Monic := by
    obtain ⟨hm, hdeg, he, _⟩ := PlaneEquation.vertical_degree (by omega) B hb lb a
    rw [eq] at hm hdeg he
    have ep : C l⁻¹ * P.map (evalRingHom a) =
        C l⁻¹ * MvPolynomial.eval₂ C ![X, 1, C a] B := by
      apply Polynomial.funext
      intro y
      rw [he, eval_mul, eval_C, hv]
    rw [← ep, natDegree_C_mul (inv_ne_zero hs)] at hdeg
    exact ⟨hdeg, ep.symm ▸ hm⟩
  have full := fun a => (mono a).1
  exact ⟨outer_degree P full, projected_degree hd B hb lb ib P full hv, mono⟩

end SectionConjecture.LogBound.PlaneAnchor.Comb
