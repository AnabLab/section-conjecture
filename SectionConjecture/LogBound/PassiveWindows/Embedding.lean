import SectionConjecture.LogBound.WindowErrors.Second

/-!
# Adjoining passive factors before the final window

Section 21 (`eq:ax5`) and Appendix A. Include the passive
factors on the complex side, then permute the active and
passive labels by the same gate at every window.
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

variable (q : (X ◇ Y) ⇝ Z) (b : Cell W Y)

/-- Adjoin a fixed spectator and put both registers into the
chosen order. The frequency register remains first. -/
def augment (x : Cell W (B ◇ X)) : Cell W (B ◇ Z) :=
  run (idG ⨷ q) (run assocG (x ⊠ b))

/-- The passive factor cancels exactly for a pair of operands. -/
theorem preserves : Isometry (augment (B := B) q b) := by
  refine Isometry.of_dist_eq fun x y => ?_
  rw [augment, augment, dist_run, dist_run, dist_pack_right]

/-- Undo the final gate of the moving operand inside the isometry.
The same inverse acts on the second operand. -/
def embed (g : (B ◇ X) ⇝ (B ◇ X)) (x : Cell W (B ◇ X)) : Cell W (B ◇ Z) :=
  augment q b (run (invG g) x)

/-- This direction of the embedding leaves the passive register
entirely out of the finite-place calculation. -/
theorem isometry (g : (B ◇ X) ⇝ (B ◇ X)) : Isometry (embed q b g) :=
  (preserves q b).comp (isometry_run _)

/-- In particular this holds for the discrete Fourier transform
on the entire frequency register, before selecting a window. -/
theorem frequency (d : B ⇝ B) (x : Cell W (B ◇ X)) :
    run (d ⨷ idG) (augment q b x) = augment q b (run (d ⨷ idG) x) := by
  unfold augment
  circuit

variable [HasInterchange]

/-- One window with the same spectator. -/
theorem commutes (i : Fin P) (x : Cell W (beltP P m ◇ X)) :
    scan i (augment q b x) = augment q b (scan i x) := by
  rw [augment, scan_run, scan_pack, augment]

/-- A repeated reference requires no Fourier or window error. -/
theorem repeated (i : Fin P) (y : Cell W X) :
    scan i (augment q b (cellO W (beltP P m) ⊠ y)) =
      cellO W (rackP m) ⊠ run q (y ⊠ b) := by
  rw [commutes, scan_repeat, augment, run_assoc, run_par, run_id]

end
end SectionConjecture.LogBound.PassiveWindows
