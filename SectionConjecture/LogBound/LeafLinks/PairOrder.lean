import SectionConjecture.LogBound.LeafLinks.Join

/-!
# A joint active register for the sample and the reference

Trcal 153–189 and trwindow 314–355. The final transport and the
reference tree may use both pages. The Fourier gate still acts
only on the moving page and the belt.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LeafLinks

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit ShiftedLattice CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost Construction FinitePanels PassiveWindows
open scoped Classical

local instance : InterpolationSystem := recovery.sky

variable {ι : Type} {W : Env ι} {B X D Q Y H R Z : ThermalReg W.thermalScale}

/-- Include the active scalar pages beside the moving pages. Only
their spare slots and the old moving tray go to the spectator. -/
def pairOrder (w : (X ◇ D ◇ Q) ◇ R ⇝ Z) (b : Y ◇ H ⇝ R) :
    ((X ◇ Y) ◇ D) ◇ (Q ◇ H) ⇝ Z :=
  assocG ⨟ (idG ⨷ invG assocG) ⨟ weaveG ⨟ (idG ⨷ b) ⨟ w

/-- Interleave the trays after the moving sample has already coupled
the moving pages with the belt. The scalar pages can take part in
the later reference calibration. -/
theorem pair_regroup (w : (X ◇ D ◇ Q) ◇ R ⇝ Z) (b : Y ◇ H ⇝ R)
    (u : Cell W (B ◇ X)) (d : Cell W D) (q : Cell W Q) (y : Cell W Y) (v : Cell W H) :
    run (idG ⨷ w) (run assocG (run assocG (u ⊠ (d ⊠ q)) ⊠ run b (y ⊠ v))) =
      augment (pairOrder w b) (q ⊠ v) (run assocG (run assocG (u ⊠ y) ⊠ d)) := by
  unfold augment pairOrder weaveG wakeG
  circuit

/-- Tensor the unpadded moving gate with the identity on the active
scalar pages. The rest of the scalar tray stays passive. -/
def besideGate (Y : ThermalReg W.thermalScale) (g : B ◇ X ⇝ B ◇ X) :
    B ◇ (X ◇ Y) ⇝ B ◇ (X ◇ Y) :=
  invG assocG ⨟ (g ⨷ idG) ⨟ assocG

theorem pair_padded {n : ℕ} (w : (X ◇ ampR (X ◇ Y) n ◇ Q) ◇ R ⇝ Z) (b : Y ◇ H ⇝ R)
    (g : B ◇ X ⇝ B ◇ X) (x : Cell W X) (y : Cell W Y) (v : Cell W H) :
    run (idG ⨷ w) (run assocG
        (run (besideGate _ g) (cellO W B ⊠ x ⊠ cellO W (ampR (X ◇ Y) n ◇ Q)) ⊠ run b (y ⊠ v))) =
      augment (pairOrder w b) (cellO W Q ⊠ v)
        ((besideGate _ (besideGate Y g)).enter
          (cellO W B ⊠ ((x ⊠ y) ⊠ amp (cellO W (X ◇ Y)) n))) := by
  have he {A : ThermalReg W.thermalScale} (f : A ⇝ A) (z : Cell W A) :
      f.enter z = run f z := Cell.ext (Cell.run_val f z).symm
  rw [he, ArchProducts.empty, (HasCellAction.wired W).base_pair]
  unfold besideGate
  rw [run_seq, run_seq, run_inv_assoc, run_par, run_id,
    run_seq, run_seq, run_inv_assoc, run_par, run_id,
    run_seq, run_seq, run_inv_assoc, run_par, run_id]
  exact pair_regroup w b _ _ _ _ _

variable {P N n : ℕ} [NeZero P] [NeZero N] {m : ι → ℕ} [∀ i, NeZero (m i)]

/-- Use the first slots of the moving tray for all amplifier copies
of the pair. The scalar tray may also have an active prefix. -/
def pairLayout (hd : D = ampR (X ◇ Y) n ◇ Q)
    (w : (X ◇ D) ◇ R ⇝ Z) (b : Y ◇ H ⇝ R) :
    ((X ◇ Y) ◇ ampR (X ◇ Y) n) ◇ (Q ◇ H) ⇝ Z := by
  subst D
  exact pairOrder w b

theorem pair_transfer (hp : P = N) (hd : D = ampR (X ◇ Y) n ◇ Q)
    (w : (X ◇ D) ◇ R ⇝ Z) (b : Y ◇ H ⇝ R) (g : beltP N m ◇ X ⇝ beltP N m ◇ X)
    (x : Cell W X) (y : Cell W Y) (v : Cell W H) :
    transfer hp (run (idG ⨷ w) (run assocG
        (run (besideGate _ g) (cellO W (beltP N m) ⊠ x ⊠ cellO W D) ⊠ run b (y ⊠ v)))) =
      augment (pairLayout hd w b) (cellO W Q ⊠ v)
        ((besideGate _ (besideGate Y (gate hp g))).enter
          (cellO W (beltP P m) ⊠ ((x ⊠ y) ⊠ amp (cellO W (X ◇ Y)) n))) := by
  subst D N
  exact pair_padded w b g x y v

/-- The same ordering puts an arbitrary joint reference in the two
active pages. It need not split as a product of page states. -/
theorem pair_reference (hd : D = ampR (X ◇ Y) n ◇ Q)
    (w : (X ◇ D) ◇ R ⇝ Z) (b : Y ◇ H ⇝ R) (u : Cell W (X ◇ Y)) (v : Cell W H) :
    run (pairLayout hd w b) ((u ⊠ amp (cellO W (X ◇ Y)) n) ⊠ (cellO W Q ⊠ v)) =
      run w (run (idG ⨷ b) (run weaveG (u ⊠ (cellO W D ⊠ v)))) := by
  subst D
  change run (pairOrder w b) _ = _
  rw [ArchProducts.empty, (HasCellAction.wired W).base_pair]
  unfold pairOrder
  circuit

end
end SectionConjecture.LogBound.LeafLinks
