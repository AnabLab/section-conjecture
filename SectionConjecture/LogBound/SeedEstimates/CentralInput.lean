import SectionConjecture.LogBound.SeedEstimates.FramePage

/-!
# Input coordinates of the issued page

Trmark 298–318, 372–378. Put the correction of each marked seed into
the order used by the two charts. This works before evaluating either
chart. The change is the same at every occurrence of a given grade.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.M5.FrameReset

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence PeriodBounds
open Grid HodgeBounds HodgeBounds.DiagramBounds HodgeBounds.FourierGates Arena
open Schanuel Circuit BundleLabels Seating Transport Transport.PeriodCalibration
open HodgeState ArchSlice.Wire.Letters Matrix CircleSeed DigitWindows
open scoped Alphabet

variable {B : Type} {ι : B → Type} [∀ b, DecidableEq (ι b)] [∀ b, Fintype (ι b)]
    {R : B → ℕ → Type} (d : ∀ b (K : Region), R b K.len → GL (ι b) ℤ_[2])
    {σ : BlockShape} {U : PairedData} (p : BlockPage ι R σ U)

/-- From the issued coordinates to the measured ones, in the original block order. -/
def inputChange : U.X ≃+ U.X :=
  p.order.symm.trans ((AddEquiv.piCongrRight fun j => move d (p.blocks j).feed).trans p.order)

variable {k : ℝ} {a : ThermalData k} {t : Therm} (W : GridW a t)

/-- Read the central flags on the unchanged page. The ordered input change recovers
the original register, including every anchor. -/
theorem inputChange_value (x : Flags ι R) :
    run (inputChange d p).toEquiv
      (p.value t.width (states W (fun b K q => placed (d b K q) (x b K q)))) =
    p.value t.width (states W x) := by
  let Z := SamplePages.sources p.blocks
  let central := states W (fun b K q => placed (d b K q) (x b K q))
  let h : Z.Z ≃+ Z.Z := AddEquiv.piCongrRight fun j => move d (p.blocks j).feed
  have step : run h.toEquiv (Z.emit t.width central) = Z.emit t.width (states W x) := by
    have eq : ∀ j, (change d (p.blocks j).feed).emit t.width central =
        (p.blocks j).feed.emit t.width (states W x) := by
      intro j
      cases p.blocks j with
      | anchor _ => rfl
      | seed b q e => exact placed_emit (d b _ q) (x b _ q) W _ e
    have paired := congrArg (fun z : ∀ j : Z.J, a.c.fuel.A (Z.X j) => packPi z) (funext eq)
    simp only [change_emit, packPi_run] at paired
    exact paired
  change run _ (run p.order.toEquiv (Z.emit t.width central)) =
    run p.order.toEquiv (Z.emit t.width (states W x))
  rw [← step, ← run_seq, ← run_seq]
  congr 1
  exact Equiv.ext fun z => by
    simp [inputChange, h]
    rfl

end SectionConjecture.LogBound.SeedEstimates.M5.FrameReset
