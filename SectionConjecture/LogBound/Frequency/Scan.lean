import SectionConjecture.LogBound.Frequency.Split
import SectionConjecture.LogBound.Flags.Windows

/-!
# From the frequency cuts to the scan on cells

Lemma 21.3 (`lem:sampled`), equations (21.4) and (22.1).
The signed cut is exactly the scan of [S]. This identifies its
real output on cells and gives the joint mean-square contraction
required for the phase estimates.
-/

open Matrix

namespace SectionConjecture.LogBound.Frequency

noncomputable section

open OAI.NumberTheory.Transcendence
open Schanuel Schanuel.Presentation Schanuel.Window Filter
open scoped Kronecker

variable {ι : Type} {P : ℕ} [NeZero P] (p : Fin P)
  (m : ι → ℕ) [∀ i, NeZero (m i)]

open Schanuel.Circuit

/-- The full pair has exactly twice the number of windows times
the dimension of one present, including the passive register. -/
theorem ratio (X : Reg ι) (i : ι) :
    ((Reg.const ι Bool).prod ((belt P m).prod X)).bulk i /
      ((rack m).prod X).bulk i = 2 * (P : ℝ) := by
  rw [div_eq_iff (((rack m).prod X).bulk.pos i).ne']
  change ((Presentation.Frame.const ι Bool).prod ((belt P m).toFrame.prod X)).dim i =
    2 * (P : ℝ) * ((rack m).toFrame.prod X).dim i
  rw [Presentation.Frame.dim_prod, Presentation.Frame.dim_prod, Presentation.Frame.dim_prod,
    belt_dim]
  change (Fintype.card Bool : ℝ) * _ = _
  rw [Fintype.card_bool, Nat.cast_ofNat, mul_assoc, mul_assoc]

variable [Presentation.Sound] {W : Env ι} {d : Bulk ι} {m}
  {X : ThermalReg W.thermalScale}

/-- An operand already normalized to the common bulk scale gives the
same present as the canonical scan of the full cell. -/
theorem scan_at (x : Cell W (beltP P m ◇ X))
    (h : W.Fits (beltP P m ◇ X).bulk d) (k : W.Fits d (rackP m ◇ X).bulk) :
    (scan p x).val = ((split p m X).present (x.plate h)).rescale k := by
  change (scan p x).val = (latRun p (x.plate h)).rescale k
  rw [latRun_rescale, Cell.rescale_plate, scan_val]

/-- Average contraction for the whole list, with the normalization
of the recovery estimates. No per-window contraction is required. -/
theorem meanSq_le (x y : Cell W (beltP P m ◇ X)) :
    Flags.meanSq (fun j : Fin P => dist (scan j x) (scan j y)) ≤ dist x y ^ 2 := by
  have h := (scan_flag (P := P) (m := m) (W := W) (X := X)).dist_sum_le x y
  rw [Flags.meanSq, ← Finset.mul_sum]
  exact (inv_mul_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos P))).mpr h

end
end SectionConjecture.LogBound.Frequency
