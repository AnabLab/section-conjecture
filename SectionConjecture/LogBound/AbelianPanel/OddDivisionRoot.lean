import SectionConjecture.LogBound.AbelianPanel.OddDivisionComparison
import SectionConjecture.LogBound.PathLifts.Odd

/-!
# The geometric root of the torsion-normalized marking

The translated marking has the canonical odd splitting at the initial
point. At another point, add the divided increment to that same splitting.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems GeometricFamilies AGp

namespace SectionConjecture.LogBound.AbelianPanel

variable {H : Hall} {G : AGp (Sp H.E)} {h n : ℕ} [ExpTheory]
    (m : G.Mark (base H) (Fin h)) (hm : m.Integral)
    (num : Fin h → ℤ) (hn : Odd n)

/-- Relative to the odd splitting, only the difference of logarithms is
divided as a Lie vector. This formula also holds at level one. -/
theorem shiftDivision_root (hg : G.Good) (l : ℕ) {X : G.pt (base H)}
    (L : G.Lie (base H)) (e : G.exp (base H) L = X)
    (L₀ : G.Lie (base H)) (h₀ : (m.int hm num).val = n • L₀) :
    (shiftDivision (markOfLog m hm hg (2 ^ l) L e) (splitMod num hn l)).root =
      PathLifts.split n (2 ^ l) (G.exp (base H) L₀) +
        G.exp (base H) (((2 ^ l : ℕ) : ℂ)⁻¹ • (L - L₀)) := by
  apply sub_eq_iff_eq_add.mp
  apply PathLifts.split_unique (hn.coprime_two_left.pow_left l)
  · have hne : ((2 ^ l : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
    rw [smul_sub, PathCoordinates.Mark.projects, ← map_nsmul,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_inv_smul₀ hne, map_sub, e, sub_sub_cancel]
  · rw [smul_sub, shiftDivision_root_nsmul num hn m hm hg l L e L₀ h₀, sub_self]

variable (E : G.VecExt) (Z : E.total.pt (Sp.pt (algebraMap H.E H.A))) (hg : G.AbVar)
    (L : C(H.Mark, E.total.Lie (base H)))
    (hL : ∀ v, E.total.exp (base H) (L v) = atMark E.total Z v)
    (L₀ : E.total.Lie (base H))
    (hz : n • L₀ = (E.liftZ (base H) (m.int hm num)).val)

include hz in
set_option maxHeartbeats 400000 in
/-- The same numerator that clears the relative period row gives the
canonical root on every finite division cover. -/
theorem shiftedDivisionMark_root (l : ℕ) (v : H.Mark) :
    (shiftedDivisionMark E Z hg m hm L hL num hn l v).root =
      PathLifts.split n (2 ^ l) (G.exp (base H) (E.p.d (base H) L₀)) +
        G.exp (base H) (((2 ^ l : ℕ) : ℂ)⁻¹ • E.p.d (base H) (L v - L₀)) := by
  rw [map_sub]
  refine shiftDivision_root m hm num hn hg.toGood l _ (project_log E Z v (L v) (hL v))
    (E.p.d (base H) L₀) ?_
  rw [← map_nsmul, hz, VecExt.d_liftZ]

include hz in
set_option maxHeartbeats 400000 in
/-- The positive label subtracts the corresponding period before dividing
the increment. The odd splitting itself is independent of the label. -/
theorem shiftedDivisionMark_point (l : ℕ) (v : H.Mark) (z : Fin h → ℤ) :
    (shiftedDivisionMark E Z hg m hm L hL num hn l v).point (Marking.reduce (2 ^ l) z) =
      PathLifts.split n (2 ^ l) (G.exp (base H) (E.p.d (base H) L₀)) +
        G.exp (base H) (((2 ^ l : ℕ) : ℂ)⁻¹ •
          (E.p.d (base H) (L v - L₀) - (m.int hm z).val)) := by
  rw [PathCoordinates.Mark.point, shiftedDivisionMark_root m hm num hn E Z hg L hL L₀ hz]
  have basis : (shiftedDivisionMark E Z hg m hm L hL num hn l v).basis =
      cycleBasis m hm hg.toGood (2 ^ l) := rfl
  rw [basis, cycleBasis_reduce, AGp.divide, smul_sub, map_sub (G.exp (base H)), add_sub_assoc]

set_option maxHeartbeats 400000 in
/-- Over the reference point the chosen root is precisely the canonical
division in the cyclic group of the endpoint. -/
theorem shiftedDivisionMark_origin (o : H.Mark)
    (ho : n • L o = (E.liftZ (base H) (m.int hm num)).val) (l : ℕ) :
    (shiftedDivisionMark E Z hg m hm L hL num hn l o).root =
      PathLifts.split n (2 ^ l) (atMark G (E.p.pt _ Z) o) := by
  rw [shiftedDivisionMark_root m hm num hn E Z hg L hL (L o) ho, sub_self,
    map_zero, smul_zero, map_zero, add_zero, project_log E Z o (L o) (hL o)]

end SectionConjecture.LogBound.AbelianPanel
