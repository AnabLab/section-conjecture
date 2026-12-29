import SectionConjecture.LogBound.PlaneAnchor.RegularDirection
import SectionConjecture.LogBound.PlaneAnchor.SlopeGeometry

/-!
# A direction with both resultant tests nonzero

Use the free slope for simplicity, excluding the finitely many centres
on the curve. The calculation at infinity fixes the resultant degree
independently of the chosen smooth member.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Comb

open Polynomial

open scoped Polynomial.Bivariate

private theorem of_regular {d : ℕ} {l : ℂ} (ne : l ≠ 0) (P : ℂ[X][Y])
    (deg : P.natDegree = d) (order : (ramification d P).natDegree = d * (d - 1))
    (reg : let B := P.resultant P.derivative P.natDegree (P.natDegree - 1)
      B ≠ 0 ∧ B.resultant B.derivative B.natDegree (B.natDegree - 1) ≠ 0) :
    directionValue d (d * (d - 1)) l P ≠ 0 := by
  rw [deg] at reg
  change ramification d P ≠ 0 ∧
    ramification (ramification d P).natDegree (ramification d P) ≠ 0 at reg
  rw [order] at reg
  refine mul_ne_zero ne (mul_ne_zero ?_ reg.2)
  rw [← order, coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr reg.1

theorem good_direction {d : ℕ} (hd : 3 ≤ d) (G : MvPolynomial (Fin 3) ℂ)
    (hom : G.IsHomogeneous d) (lead : MvPolynomial.eval ![1, 0, 0] G ≠ 0)
    (inf : ∀ y : ℂ, MvPolynomial.eval ![y, 0, 1] G = 0 →
      MvPolynomial.eval ![y, 0, 1] (MvPolynomial.pderiv 0 G) ≠ 0)
    (F : MvPolynomial (Fin 2) ℂ)
    (aff : ∀ x y : ℂ, MvPolynomial.eval ![x, y] F = MvPolynomial.eval ![y, 1, x] G)
    (sm : ∀ v, MvPolynomial.eval v F = 0 → MvPolynomial.eval v (MvPolynomial.pderiv 0 F) = 0 →
      MvPolynomial.eval v (MvPolynomial.pderiv 1 F) ≠ 0)
    (L : ℂ[X]) (hl : ∀ s, L.eval s = MvPolynomial.eval ![1, 0, -s] G) :
    ∃ s, directionValue d (d * (d - 1)) (L.eval s) (shear s F) ≠ 0 := by
  classical
  have hL : L ≠ 0 := fun e => lead (by simpa [e] using (hl 0).symm)
  obtain ⟨s, hs, reg⟩ := regular_direction F sm L.roots.toFinset
  have ne : L.eval s ≠ 0 := fun z =>
    hs (Multiset.mem_toFinset.mpr ((mem_roots hL).mpr z))
  obtain ⟨deg, order, fibers⟩ :=
    slope_geometry hd G hom lead inf F aff s ((hl s).symm.trans_ne ne)
  refine ⟨s, of_regular ne (shear s F) deg order ?_⟩
  specialize reg 1 one_ne_zero
  have e : CC (1 : ℂ) * shear s F = shear s F := by simp [CC]
  rw [e] at reg
  exact reg ((lt_of_lt_of_le (by decide : 0 < 3) hd).trans_eq deg.symm)
    (fun x => (fibers x).1.trans deg.symm)

end SectionConjecture.LogBound.PlaneAnchor.Comb
