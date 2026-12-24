import SectionConjecture.LogBound.Flags.Receiver

/-!
# Signal units on the receiving flat

Sections 15–16 and 20 (trmark.tex, lines 73–83). Divide raw
distances by a single positive number. The CAT(0) inequality and
the whole square law on a two-row chart survive the change of
units, including the doubled profiles used in Lemma 15.1.
-/

namespace SectionConjecture.LogBound.SignalReadings

noncomputable section
open Flags
open scoped Classical

variable {R : ℝ} {X : Type} [PseudoMetricSpace X]
    {A : Type} [AddCommGroup A] {n cap : ℕ}

/-- A point whose distance is measured in units of R. -/
structure Normal (h : 0 < R) (X : Type) where
  val : X

variable (h : 0 < R)

instance : PseudoMetricSpace (Normal h X) where
  dist x y := dist x.val y.val / R
  dist_self x := by rw [dist_self, zero_div]
  dist_comm x y := by rw [dist_comm]
  dist_triangle x y z := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (dist_triangle _ _ _) h.le

/-- The raw midpoint equations are equivalent to the ones in signal units. -/
theorem midpoints (hc : Midpoints X) : Midpoints (Normal h X) := by
  have half (x y z : Normal h X) (hz : 2 * dist x z = dist x y) :
      2 * dist x.val z.val = dist x.val y.val := by
    change 2 * (dist x.val z.val / R) = dist x.val y.val / R at hz
    rwa [← mul_div_assoc, div_left_inj' h.ne'] at hz
  intro a b m ha hb z
  have hd := hc a.val b.val m.val (half a b m ha)
    (by rw [dist_comm a.val b.val]; apply half b a; rwa [dist_comm b a]) z.val
  change 4 * (dist z.val m.val / R) ^ 2 ≤ 2 * (dist z.val a.val / R) ^ 2 +
    2 * (dist z.val b.val / R) ^ 2 - (dist a.val b.val / R) ^ 2
  simp only [div_pow, ← mul_div_assoc, ← add_div, ← sub_div]
  exact div_le_div_of_nonneg_right hd (sq_nonneg _)

/-- Each coefficient of the quadratic expression is divided by R².
No extra factor is introduced for the number of slots. -/
def patch (p : Patch X n cap) : Patch (Normal h X) n cap where
  point t := ⟨p.point t⟩
  w j := p.w j / R ^ 2
  w' j := p.w' j / R ^ 2
  sq a b ha hb := by
    change (dist (p.point a) (p.point b) / R) ^ 2 = _
    rw [div_pow, p.sq _ _ ha hb, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [add_div, div_mul_eq_mul_div, div_mul_eq_mul_div]

/-- Use one normalization for the anchor, every ray and all common charts. -/
def atlas (e : Atlas A X cap) : Atlas A (Normal h X) cap where
  cold := ⟨e.cold⟩
  ray j := ⟨e.ray j⟩
  midpoint := midpoints h e.midpoint
  flat m hm c := by
    obtain ⟨p, ho, he⟩ := e.flat m hm c
    exact ⟨patch h p, congrArg Normal.mk ho, fun j q hj hq => congrArg Normal.mk (he j q hj hq)⟩

end
end SectionConjecture.LogBound.SignalReadings
