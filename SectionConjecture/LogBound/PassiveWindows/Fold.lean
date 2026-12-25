import SectionConjecture.LogBound.PassiveWindows.Terms

/-!
# Folding the transfer into the last gate

Section 21 (`eq:ax5`) and Appendix A. The transfer `a.Q` of the
second operand is part of the forward program, which is ours to
choose. It can be absorbed into the last gate of the second
operand: the folded terms have the identity as transfer, and the
same moving and target points, the same embedding, the same
geometric reading and the same window references. This is the
source analogue of the folding at the receiver used for
`FullRows.compiled_plus_eq_marked`.
-/

namespace SectionConjecture.LogBound.PassiveWindows

noncomputable section
open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit ShiftedLattice CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost
open Construction JointPlan Flags ProductDisks

local instance : InterpolationSystem := recovery.sky

open Schanuel.Pairing WindowErrors FinitePanels
open scoped Classical Kronecker

variable {ι α : Type} {u v : Term α} {P d n : ℕ} {r : Regime} {k : ℝ}

variable {c : ProductDisks.Chart r k P d}

variable [NeZero P]
attribute [local instance] Arch.nonzero

namespace Terms

variable {p : Factors c} (a : Terms u v p)

/-- The same terms with the transfer moved into the last gate of
the second operand (first the old last gate, then the transfer). -/
def fold : Terms u v p where
  X := a.X
  S := a.S
  j := a.j
  s := a.s
  A := a.A
  T b := cond b (a.T true ⨟ a.Q) (a.T false)
  Q := idG
  x := a.x
  y := a.y
  full := a.full

/-- The folded program has the identity as transfer on every window. -/
theorem fold_transfer (i : Fin P) (l : c.ι) : (a.fold.program.Q i).mat l = 1 := by
  change (1 : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix _ _ ℂ) = 1
  exact Matrix.one_kronecker_one

/-- The last gate of the first operand is unchanged. -/
theorem fold_T_false : a.fold.T false = a.T false := rfl

/-- The moving point is unchanged. -/
theorem fold_moving : a.fold.moving = a.moving := rfl

/-- The target point is unchanged. -/
theorem fold_target : a.fold.target = a.target := rfl

/-- The embedding into the larger complex register is unchanged. -/
theorem fold_inclusion : a.fold.inclusion = a.inclusion := rfl

/-- The compiled outputs are unchanged. -/
theorem fold_output (z : Term α) : a.fold.program.output z = a.program.output z := rfl

/-- The window projections of the first operand are unchanged. -/
theorem fold_left (x : a.program.full) (i : Fin P) :
    a.fold.program.left x i = a.program.left x i := rfl

variable [HasCellAction]

/-- The window references of the second operand are unchanged:
the transfer passes through the window selection. -/
theorem fold_right (y : a.program.full) (i : Fin P) :
    a.fold.program.right y i = a.program.right y i := by
  have hs : (MatrixIso.ident (beltP P c.w.m)).par (a.T true ⨟ a.Q) =
      (idG ⨷ a.T true) ⨟ (idG ⨷ a.Q) := by
    ext : 1
    funext l
    change (1 : Matrix _ _ ℂ) ⊗ₖ (a.Q.mat l * (a.T true).mat l) =
      (1 ⊗ₖ a.Q.mat l) * (1 ⊗ₖ (a.T true).mat l)
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  change (idG ⨷ idG : (rackP c.w.m ◇ a.X) ⇝ _).enter
      (scan i (((MatrixIso.ident (beltP P c.w.m)).par (a.T true ⨟ a.Q)).enter y)) =
    (idG ⨷ a.Q : (rackP c.w.m ◇ a.X) ⇝ _).enter
      (scan i (((MatrixIso.ident (beltP P c.w.m)).par (a.T true)).enter y))
  have hi : (idG ⨷ idG : (rackP c.w.m ◇ a.X) ⇝ _) = idG := by
    ext : 1
    funext l
    exact Matrix.one_kronecker_one
  rw [hs, hi, ScanReading.enter_eq, ScanReading.enter_eq, ScanReading.enter_eq,
    ScanReading.enter_eq, Wires.run_id, Wires.run_seq, scan_run]

/-- The geometric reading is unchanged. -/
theorem fold_geometric (b : Hall c.F.C (c.Y ◇ p.q.reg)) :
    a.fold.geometric b = a.geometric b := by
  change dist _ (run a.j (run idG (run (a.T true ⨟ a.Q) a.y) ⊠ a.s)) = _
  rw [Wires.run_id, Wires.run_seq]
  rfl

end Terms

end
end SectionConjecture.LogBound.PassiveWindows
