import SectionConjecture.LogBound.LeafLinks.Placement
import SectionConjecture.LogBound.LeafLinks.ProductGate

/-!
# Empty transport modes on the scalar page

Trcal 449–478 and trwindow 314–355. The terminal operation uses
extra modes before the original scalar page. They enter both
operands in the same state.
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

variable {ι : Type} {W : Env ι} {X Y D H M R : ThermalReg W.thermalScale}

/-- Install the transport modes as the first part of the active
scalar page. The unused tray is the final factor. -/
def scalarOrder (Y : ThermalReg W.thermalScale) (e : M ◇ H ⇝ R) :
    (M ◇ Y) ◇ H ⇝ Y ◇ R :=
  (swapG ⨷ idG) ⨟ assocG ⨟ (idG ⨷ e)

/-- Add the empty modes to a joint reference, retaining any coupling
of the two pages. -/
def interpose (M : ThermalReg W.thermalScale) (x : Cell W (X ◇ Y)) :
    Cell W (X ◇ M ◇ Y) :=
  run (assocG ⨟ (idG ⨷ swapG)) (x ⊠ cellO W M)

theorem interpose_pair (M : ThermalReg W.thermalScale) (x : Cell W X) (y : Cell W Y) :
    interpose M (x ⊠ y) = x ⊠ cellO W M ⊠ y := by
  rw [interpose, run_seq, run_assoc, run_par, run_id, run_swap]

theorem scalarOrder_run (e : M ◇ H ⇝ R)
    (he : run e (cellO W M ⊠ cellO W H) = cellO W R) (y : Cell W Y) :
    run (scalarOrder Y e) ((cellO W M ⊠ y) ⊠ cellO W H) = y ⊠ cellO W R := by
  rw [scalarOrder, run_seq, run_par, run_swap, run_id, run_seq, run_assoc, run_par, run_id, he]

/-- The tray order removes the auxiliary modes from the reference
exactly. No factorization of the reference is needed. -/
theorem scalarOrder_weave (e : M ◇ H ⇝ R) (x : Cell W (X ◇ Y))
    (d : Cell W D) (h : Cell W H) :
    run (idG ⨷ scalarOrder Y e) (run weaveG (interpose M x ⊠ (d ⊠ h))) =
      run weaveG (x ⊠ d ⊠ run e (cellO W M ⊠ h)) := by
  unfold scalarOrder interpose weaveG wakeG
  circuit

/-- The scalar preparation may be evaluated in the presence of
the transport modes. Only the final transport uses those modes. -/
theorem scalarOrder_columns {L : Type} (e : M ◇ H ⇝ R)
    (he : run e (cellO W M ⊠ cellO W H) = cellO W R)
    (F : SignalTerms.Tree L) (g : L → Y ⇝ Y) (y : L → Cell W Y) :
    run (scalarOrder Y e)
      ((F.value fun i => run (idG ⨷ g i) (cellO W M ⊠ y i)) ⊠ cellO W H) =
      (F.value fun i => run (g i) (y i)) ⊠ cellO W R := by
  rw [← scalarOrder_run e he]
  have h := PlacementMean.carry F (isometry_pack_left (cellO W M))
    (fun i => run (g i) (y i)) (fun i => run (idG ⨷ g i) (cellO W M ⊠ y i))
    (fun i => by rw [run_par, run_id])
  rw [h]

end
end SectionConjecture.LogBound.LeafLinks
