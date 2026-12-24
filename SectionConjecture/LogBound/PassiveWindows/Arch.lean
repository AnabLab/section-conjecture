import SectionConjecture.LogBound.PassiveWindows.Embedding

/-!
# The two operands on the augmented complex register

Section 21 (`eq:ax5`) and Appendix A. Undo the last moving
gate on both operands, in the order required by the forward
arithmetic price. The transfer of the second reference remains
in place.
-/

namespace SectionConjecture.LogBound.PassiveWindows

noncomputable section
open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation Schanuel.Pairing Schanuel.Window
open Schanuel.Circuit Schanuel.ShiftedLattice
open WindowErrors
open scoped Classical

variable {ι α : Type} {W : Env ι} {B X Y Z : ThermalReg W.thermalScale}
    [Presentation.Sound] [HasCellAction]
    {P : ℕ} [NeZero P] {m : ι → ℕ} [∀ i, NeZero (m i)]

attribute [local instance] Arch.nonzero
variable {u v : Term α} (a : Arch u v P) {S U : ThermalReg a.W.thermalScale}
    (j : (a.X ◇ S) ⇝ U) (s : Cell a.W S)

/-- The common isometry into the larger complex register. -/
def place (x : Cell a.W (rackP a.m ◇ a.X)) : Cell a.W (rackP a.m ◇ U) :=
  embed j s (idG ⨷ a.T false) x

/-- Both distances are evaluated on the same active and passive registers. -/
theorem iso : Isometry (place a j s) := isometry _ _ _

/-- Undoing the last moving gate leaves precisely the window
of the augmented full array. -/
theorem actual [HasInterchange] (x : a.full) (i : Fin P) :
    place a j s (a.left x i) = scan i (augment j s x) := by
  rw [place, embed, Arch.left, ScanReading.commute, ScanReading.enter_eq,
    run_inv, commutes]

/-- Full input of the reference program, before the final gates. -/
def baseline (y : Cell a.W a.X) : a.full :=
  cellO a.W (beltP P a.m) ⊠ y

/-- Compute the reference after the passive gate and the
window-dependent change of coordinates. -/
theorem right [HasInterchange] (y : Cell a.W a.X) (i : Fin P) :
    a.right (baseline a y) i =
      run (a.Q i) (cellO a.W (rackP a.m) ⊠ run (a.T true) y) := by
  rw [Arch.right, ScanReading.commute, baseline, scan_repeat, ScanReading.enter_eq,
    ScanReading.enter_eq, run_par, run_id]

/-- Identifications constant in the frequency register reduce
to a single transported reference on the active register. -/
theorem reference [HasInterchange] (y : Cell a.W a.X) (i : Fin P)
    (q : a.X ⇝ a.X) (hq : a.Q i = idG ⨷ q) :
    place a j s (a.right (baseline a y) i) =
      cellO a.W (rackP a.m) ⊠ run j
        (run (invG (a.T false)) (run q (run (a.T true) y)) ⊠ s) := by
  rw [right, hq, run_par, run_id]
  have he (v : Cell a.W a.X) :
      run (invG (idG ⨷ a.T false)) (cellO a.W (rackP a.m) ⊠ v) =
        cellO a.W (rackP a.m) ⊠ run (invG (a.T false)) v := by
    apply run_injective (idG ⨷ a.T false)
    rw [run_inv', run_par, run_id, run_inv']
  rw [place, embed, he, augment, run_assoc, run_par, run_id]

/-- Restore the last active gate in the order of the augmented register. -/
def restore : U ⇝ U := invG j ⨟ (a.T false ⨷ idG) ⨟ j

/-- No action on the passive factor is required. -/
theorem restore_active (x : Cell a.W a.X) :
    run (restore a j) (run j (x ⊠ s)) = run j (run (a.T false) x ⊠ s) := by
  rw [restore, run_seq, run_inv, run_seq, run_par, run_id]

/-- The reading after moving the last gate back to the geometric
target. This is the distance against which `eq:realucal` is tested.
The repeated origin disappears with no factor of the rack size. -/
theorem distance [HasInterchange] (y : Cell a.W a.X) (i : Fin P)
    (q : a.X ⇝ a.X) (hq : a.Q i = idG ⨷ q)
    (z : Cell a.W U) :
    dist (cellO a.W (rackP a.m) ⊠ z) (place a j s (a.right (baseline a y) i)) =
      dist (run (restore a j) z) (run j (run q (run (a.T true) y) ⊠ s)) := by
  rw [reference a j s y i q hq, dist_pack_left, ← dist_run (restore a j), restore_active, run_inv']

end
end SectionConjecture.LogBound.PassiveWindows
