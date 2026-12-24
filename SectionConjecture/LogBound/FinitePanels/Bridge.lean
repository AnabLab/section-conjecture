import SectionConjecture.LogBound.FinitePanels.Scan
import SectionConjecture.LogBound.TargetAccuracy.Length

/-!
# Comparing actual cells with completed arrays

After (21.4) and in §23.8. Keep a finite representative for
each output of the program. For an analytic point that lives
only in the completion, interpolate along a chord in the actual
cell space. The extra cost is controlled over all windows by the
approximation of the full array and of the single target.
-/

namespace SectionConjecture.LogBound.FinitePanels

noncomputable section
open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit ShiftedLattice CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost
open Construction JointPlan Flags ProductDisks

local instance : InterpolationSystem := recovery.sky

variable {ι : Type} {F : Pod ι} {c : Pitch F}
    {s v u : c.Stock} {X Y : Safe F.C.mood} (w : Board ι)

variable (t : s.Tray) (x : Hall F.C (w.Belt F ◇ X ◇ t.reg))
    (y : Hall F.C (X ◇ t.reg)) (a : s.P (w.Belt F ◇ X)) (b : s.P X)

/-- A cell at the present frequency of the finite register. -/
abbrev present (p : Fin w.P) :=
  scan (W := F.W) (m := w.m) (X := (X ◇ t.reg).post) p
    (run (dftGate w.N ⨷ idG) x.toCell)

/-- The target repeated at the origin on the frequency rack. -/
abbrev goal := (hallO F.C (w.Rack F) ⊠ y).toCell

/-- Pointwise comparison before averaging the approximation term. -/
theorem triangle (p : Fin w.P) :
    dist (present w t x p) (goal w t y) ≤
      (dist (w.I p (s.bends t x)) (w.I p a) + dist b (s.place t y)) +
        dist (w.I p a) (s.copies (w.Rack F) b) := by
  rw [present, goal, ← scan_eq]
  refine (dist_triangle _ (w.I p a) _).trans ?_
  have h := dist_triangle (w.I p a) (s.copies (w.Rack F) b)
    (s.copies (w.Rack F) (s.place t y))
  rw [(s.iso_copies _).dist_eq] at h
  rw [add_right_comm, add_assoc]
  exact add_le_add le_rfl h

/-- Read the comparison from the completed diagram, on the actual
cells of the program. Only the sum of the two global errors is added
to the approximation allowance. The private phase test is unchanged. -/
theorem bridge :
    ∃ z : Fin w.P → Cell F.W (rackP w.m ◇ (X ◇ t.reg).post),
      Flags.rms (fun i => dist (present w t x i) (z i)) ≤
        dist (s.bends t x) a + dist b (s.place t y) ∧
      ∀ i, dist (z i) (goal w t y) ≤ dist (w.I i a) (s.copies (w.Rack F) b) := by
  let d := fun i => dist (w.I i (s.bends t x)) (w.I i a)
  let e := fun _ : Fin w.P => dist b (s.place t y)
  have hd : Flags.rms d ≤ dist (s.bends t x) a := by
    rw [Flags.rms, Real.sqrt_le_left dist_nonneg, Flags.meanSq, ← Finset.mul_sum, ← div_eq_inv_mul]
    exact w.I_dist _ _
  have he : Flags.rms e ≤ dist b (s.place t y) := by
    rw [Flags.rms, Real.sqrt_le_left dist_nonneg, meanSq]
    unfold e
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
    exact mul_le_of_le_one_left (sq_nonneg _) mul_inv_le_one
  choose z hz h using fun i => TargetAccuracy.through _ _
    (add_nonneg dist_nonneg dist_nonneg) dist_nonneg (triangle w t x y a b i)
  refine ⟨z, le_trans ?_ ((Flags.rms_add d e).trans (add_le_add hd he)), h⟩
  exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (hz i) 2) (by positivity))

end
end SectionConjecture.LogBound.FinitePanels
