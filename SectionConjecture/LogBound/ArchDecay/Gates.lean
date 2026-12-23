import SectionConjecture.LogBound.ArchDecay.Product

/-!
# Complex gates and the baseline after transfer

Lemma 22.1 (`lem:compile5`). The two last gates can be
charged on the active register. The transfer acts on the
whole present and requires bounds in both directions.
-/

namespace SectionConjecture.LogBound.ArchDecay

noncomputable section

open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation Schanuel.Pairing Schanuel.Window
open Schanuel.Circuit Schanuel.ShiftedLattice Filter
open Circuit.LatticeAction
open WireDecay (Bound decay)
open Volume (Decay)
open scoped Kronecker Classical Matrix.Norms.L2Operator

variable {ι α : Type} {W : Env ι} {X Y : ThermalReg W.thermalScale}
  [Presentation.Sound] [HasCellAction]

open ScanReading (enter_eq)
variable {a b d : ℝ} {T S : X ⇝ X} {Q : Y ◇ X ⇝ Y ◇ X}

/-- Simultaneous bounds for a gate and its inverse, in the
raw normalization before dividing by the signal scale. -/
def Within (T : X ⇝ X) (a : ℝ) : Prop :=
  (∀ ε : ℝ, 0 < ε → ∀ᶠ i in W.U, ‖T.mat i‖ ≤ Real.exp ((a + ε) / W.t i)) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in W.U, ‖T.back i‖ ≤ Real.exp ((a + ε) / W.t i)

/-- The [S] origin law directly pays for the change of baseline. -/
theorem Within.strip (h : Within T a) : Strip (T.enter (cellO W X)) (cellO W X) a := by
  rw [enter_eq]
  exact MatrixIso.strip_base (Cell W) T a h.1 h.2

/-- Adjoin an unused present without a term for its dimension. -/
theorem Within.passive (h : Within T a) (Y : ThermalReg W.thermalScale) :
    Strip (((MatrixIso.ident Y).par T).enter (cellO W (Y ◇ X))) (cellO W (Y ◇ X)) a := by
  have he : cellO W (Y ◇ X) = cellO W Y ⊠ cellO W X := Anchor.base_pair Y X
  rw [he, enter_eq]
  change Strip (run (idG ⨷ T) (cellO W Y ⊠ cellO W X)) _ a
  rw [run_par, run_id, strip_pack_left, ← enter_eq]
  exact h.strip

/-- An arbitrary gate takes an interval to an interval of the same width. -/
theorem interval {x y : Cell W X} (h : Strip x y d) (T : X ⇝ X) :
    Strip (T.enter x) (T.enter y) d := by
  rwa [enter_eq, enter_eq, strip_run]

/-- The two images of the unshifted origin. -/
theorem link (ht : Within T a) (hs : Within S b) (hq : Within Q d) :
    Strip (((MatrixIso.ident Y).par T).enter (cellO W (Y ◇ X)))
      (Q.enter (((MatrixIso.ident Y).par S).enter (cellO W (Y ◇ X)))) (a + (d + b)) :=
  (ht.passive Y).trans (hq.strip.symm.trans (interval (hs.passive Y).symm Q))

/-- Transport a one-sided bound for the entire call function. -/
theorem transport {x y : Cell W X} (h : Bound d x y) (T : X ⇝ X) :
    Bound d (T.enter x) (T.enter y) := by
  rw [enter_eq, enter_eq, Bound, call_run]
  exact h

end
end SectionConjecture.LogBound.ArchDecay
