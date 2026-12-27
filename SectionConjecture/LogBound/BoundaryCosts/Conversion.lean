import SectionConjecture.LogBound.BoundaryCosts.PhysicalCalibration

/-!
# Put the reference in physical coordinates for the geometric comparison

Trwindow 293–355 and Proof-LastGates §1. The right instruction starts in
digit coordinates. Move the conversion into its input for the comparison
with the installed reference, cancelling it in the remaining last gate.
The geometric estimates then hold for the original issued terms.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.BoundaryCosts.Physical.Installed

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit ShiftedLattice CAT Pairing
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost Construction JointPlan Flags
open ProductDisks PassiveWindows FinitePanels WindowErrors

local instance conversionSky : InterpolationSystem := recovery.sky
attribute [local instance] Arch.nonzero

variable {k ε : ℝ} {w : Regime} {m n P : ℕ} {α : Type} {u v : Term α}

section Marking

variable [NeZero P] {c : ProductDisks.Chart w k P n} {p : Factors c}
    (A : Terms u v p) (U : A.X ⇝ A.X)

/-- Comparison copy with the reference expressed in the physical active
register. The full arithmetic array, its placement and spectator are unchanged. -/
def converted : Terms u v p :=
  { A with
    y := run U A.y
    T := fun b => if b then invG U ⨟ A.T true else A.T false }

/-- The conversion affects neither operand of the final distance. -/
theorem converted_geometric (b : Hall c.F.C (c.Y ◇ p.q.reg)) :
    (converted A U).geometric b = A.geometric b := by
  have h : run (invG U ⨟ A.T true) (run U A.y) = run (A.T true) A.y := by
    rw [run_seq, run_inv]
  unfold Terms.geometric
  rw [← h]
  rfl

/-- If the right output gate is exactly the conversion, the residual
transport on the entire joint register is the identity. -/
theorem converted_terminal (hU : A.T true ⨟ A.Q = U) :
    (converted A U).terminal = idG := by
  change invG A.j ⨟ (((invG U ⨟ A.T true) ⨟ A.Q) ⨷ idG) ⨟ A.j = idG
  rw [Circuit.seq_assoc, hU, inv_seq_self, par_id_id, id_seq, inv_seq_self]

/-- In the exact case alignment need only describe the action of the
moving last gate on the chosen split point. -/
theorem converted_applied (hU : A.T true ⨟ A.Q = U) (y : Hall c.F.C (c.Y ◇ p.q.reg))
    (x : Cell c.F.W (c.Y ◇ p.q.reg).post)
    (align : run (restore A.program A.j) (beside p p.b.toCell) = beside p x) :
    applied (converted A U) y = dist x y.toCell := by
  apply applied_eq _ _ x
  rw [converted_terminal A U hU, run_id]
  exact align

end Marking

variable {Γ : Type} {g : Grouped w k n} [NeZero g.P] (lift : Fin g.m → Γ) (X : Γ → ℝ)
    (W : ∀ j, SourceReference (g.v j)) (f : ∀ j, Factors (g.v j))
    (ht : ∀ j, (W j).t ≤ (f j).t) (hq : ∀ j, (W j).q ≤ (f j).q)
    (hy : ∀ j, (f j).y = thru (ht j) (W j).y)
    (A : ∀ j, Terms u v (f j)) (U : ∀ j, (A j).X ⇝ (A j).X)
    (hw : ∀ j, |(W j).reading - X (lift j) * signal k m| ≤ ε / 32 * signal k m)

include hy hw

/-- Account for the residual transport and the placement of the
converted reference. Only the original terms appear in the conclusion. -/
theorem geometric_sum_converted
    (ha : Flags.rms (fun j => applied (converted (A j) (U j)) (thru (hq j) (W j).b)) +
        Flags.rms (fun j => dist (run (A j).j (run (U j) (A j).y ⊠ (A j).s))
          ((W j).extend (p := f j) (ht j) (hq j)).toCell) ≤
          (3 * ε / 32) * signal k m) :
    ∑ j, ((A j).geometric (f j).b - X (lift j) * signal k m) ^ 2 ≤
      g.m * (ε / 8 * signal k m) ^ 2 := by
  simpa only [converted_geometric] using
    geometric_sum lift X W f ht hq hy (fun j => converted (A j) (U j)) hw ha

/-- Exact reference placement leaves just the scalar endpoint comparison,
on the same trays and markings as the installed distance. -/
theorem geometric_sum_of_conversion
    (hU : ∀ j, (A j).T true ⨟ (A j).Q = U j)
    (place : ∀ j, run (A j).j (run (U j) (A j).y ⊠ (A j).s) =
      ((W j).extend (p := f j) (ht j) (hq j)).toCell)
    (x : ∀ j, Cell (g.v j).F.W ((g.v j).Y ◇ (f j).q.reg).post)
    (align : ∀ j, run (restore (A j).program (A j).j) (beside (f j) (f j).b.toCell) =
      beside (f j) (x j))
    (scalar : Flags.rms (fun j => dist (x j) (thru (hq j) (W j).b).toCell) ≤
      (3 * ε / 32) * signal k m) :
    ∑ j, ((A j).geometric (f j).b - X (lift j) * signal k m) ^ 2 ≤
      g.m * (ε / 8 * signal k m) ^ 2 := by
  refine geometric_sum_converted lift X W f ht hq hy A U hw ?_
  have ha (j) := converted_applied (A j) (U j) (hU j) (thru (hq j) (W j).b) (x j) (align j)
  simpa [ha, place, Flags.rms, Flags.meanSq] using scalar

end
end SectionConjecture.LogBound.BoundaryCosts.Physical.Installed
