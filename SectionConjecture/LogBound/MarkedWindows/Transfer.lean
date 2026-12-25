import SectionConjecture.LogBound.MarkedWindows.Relative

/-!
# The transfer of a receiver program in its last gate

Lemma 22.1 (`lem:compile5`) and trchoice.tex §23.1, item 4. The positive price of a compiled
reading is the receiver limit of its marked row when the transfer at the window is the identity
(`FullRows.compiled_plus_eq_marked`). The relative receiver of a program
(`Row.Program.relReceiver`) uses the program's own transfer. So we move the transfer into the
last gate:

* `Row.Program.untransfer`: last gate `transfer · last` and the identity transfer;
* `Row.Program.untransfer_left`, `Row.Program.untransfer_right`: both true inputs are unchanged,
  by `product_passive_inverse_act` and `identity_passive_inverse_act`;
* `paid_untransfer`: so are the costs `Paid`, which involve only the compiled outputs and the
  true inputs;
* `relList_transfer`: every entry of the relative list then has the identity transfer, the
  hypothesis `hQ` of `FullRows.compiled_plus_eq_marked`;
* `Reverse.Local.forward_plus`, `Reverse.Local.forward_minus`: the prices of a finite entry are
  those of its compiled reading, the form in which `FullRows` states them.
-/

namespace SectionConjecture.LogBound.Reverse

noncomputable section

open OAI.NumberTheory.Transcendence Schanuel Schanuel.ShiftedLattice
open Volume Construction
open Schanuel.Presentation Schanuel.Circuit
open PadicSchanuel.LocalWeights PadicSchanuel.LatticeGeometry
open ValuedAction
open scoped Classical ValuedScan
open Matrix Tensor Schanuel.Pairing Schanuel.Window

variable [HasFullValueGroup] [ValuedLatticeLaws] {α : Type} {u v : Term α} {P : ℕ} [NeZero P]

attribute [local instance] Local.nonzero

/-- The forward positive price of a finite entry is that of its compiled reading. -/
theorem Local.forward_plus (a : Local u v P) (q : ℝ) :
    a.forward.plus q = (a.A.reading a.p a.T a.Q).plus q := rfl

/-- The forward negative price of a finite entry is that of its compiled reading. -/
theorem Local.forward_minus (a : Local u v P) (q : ℝ) :
    a.forward.minus q = (a.A.reading a.p a.T a.Q).minus q := rfl

end

end SectionConjecture.LogBound.Reverse

namespace SectionConjecture.LogBound.MarkedWindows

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid ValuedLattice DigitWindows Groups
open scoped Alphabet
open Filter Topology
open Flags DigitBlocks ScalarCopy Ranks Realization
open MarkedWires ShortTranslations
open FlagChanges
open OAI.NumberTheory.Transcendence.PadicSchanuel
open PolyAction PolynomialFrames
open Matrix RegisterMatch JointFlags NominatedFrames TorusCovariance
open scoped Classical
open TerminalFrames LocalWeights
open EndpointFlags
open TorusActions FourierFrames OrderedBounds
open scoped Kronecker
open Tensor Schanuel Schanuel.Presentation Schanuel.ShiftedLattice
open PadicSchanuel.LatticeGeometry
open OAI.Analysis
open scoped ValuedScan
open Schanuel.Window (belt rack)
open FrequencySlots
open Schanuel.Circuit ValuedAction
open ValuedScan (scan)
open PhysicalWindows
open Schanuel.Pairing

section Gates

variable [HasFullValueGroup] {ι : Type} {V : ValuedEnvironment ι}
  {R F : Reg ι}

/-- The passive extension of the identity gate has the identity matrix. -/
theorem identity_passive_matrix (i : ι) :
    ((Gate.identity V R).passive F).matrix i = 1 := by
  ext a b
  simp [Gate.passive, Gate.identity]

/-- The inverse of the passive identity gate fixes every point. -/
theorem identity_passive_inverse_act [ValuedLatticeLaws] (y : ValuedOriginComponent V (F.prod R)) :
    ((Gate.identity V R).passive F).inverse.act y = y := by
  apply Component.ext
  rw [Gate.value]
  refine (ValuedLattice.push_congr y.val (.of_forall fun i => ?_)).trans y.val.push_one
  simp [Gate.mat, Gate.inverse, Gate.passive, Gate.identity]

/-- The inverse of a passive product undoes its first factor first. -/
theorem product_passive_inverse_act [ValuedLatticeLaws] (T L : Gate V R)
    (y : ValuedOriginComponent V (F.prod R)) :
    ((WindowReindex.product T L).passive F).inverse.act y =
      (L.passive F).inverse.act ((T.passive F).inverse.act y) := by
  apply Component.ext
  rw [Gate.value, Gate.value, Gate.value, ValuedLattice.push_push]
  refine ValuedLattice.push_congr y.val (.of_forall fun i => ?_)
  simp [Gate.mat, Gate.inverse, Gate.passive, WindowReindex.product, _root_.mul_inv_rev,
    ← Matrix.mul_kronecker_mul]

end Gates

variable {h d : ℕ} {K : Region} {Z : Systems} {S : Polylogarithm.Shape}
  {I : Type} [Fintype I] [DecidableEq I] {d₀ : ℕ} [HasFullValueGroup]
  {b : RegisterMatch.Layout Z S I d₀} {i : S.Q} {C : b.shape.Code}

section Rows

variable [OperatorBounds] {ι : Type} {β : ChargeScale ι} {s : ι → Side}
    {p : ∀ j, NonarchimedeanPrice ℂ (β.t j)}
    {X : Type} [PseudoMetricSpace X] {P : ℕ} [NeZero P]

local notation "W" => β.envₚ s p

attribute [local instance] Row.ne

namespace Row.Program

variable {α : Type} {u v : Term α} {a : Row b K C i h d P (β.envₚ s p) X} (A : a.Program u v)

/-- Move the transfer of a program into its last gate. -/
def untransfer : a.Program u v where
  code := A.code
  reset := A.reset
  last := WindowReindex.product A.transfer A.last
  transfer := Gate.identity W (active a.run)

/-- The true first input does not see the transfer. -/
theorem untransfer_left : A.untransfer.left = A.left := rfl

/-- The true second input is unchanged: the transfer is now undone inside the last gate. -/
theorem untransfer_right [ValuedLatticeLaws] (y : a.full) :
    A.untransfer.right y = A.right y := by
  simp only [right, untransfer, identity_passive_inverse_act, product_passive_inverse_act]

end Row.Program

open FlagReceivers Volume WindowErrors
attribute [local instance] Operands.lattice Operands.book Operands.metric Operands.priced

variable [ValuedLatticeLaws] {n r : ℕ} {α : Type} {u v : Term α} {R σ : ℝ}
    (a : Fin r → Row b K C i h d P (β.envₚ s p) X)
    (o : Fin n ≃ Fin r × Fin P) (e : Equiv.Perm (Fin n)) (j : Test)
    (A : ∀ t, (a t).Program u v) (c : ∀ t, (a t).Calculation)

/-- The costs do not see where the transfer is put. -/
theorem paid_untransfer (δ : EndpointFlags.Profile W) :
    Paid a j (fun t => (A t).untransfer) δ R σ ↔ Paid a j A δ R σ := by
  simp only [Paid, Row.Program.untransfer_right]
  rfl

omit [ValuedLatticeLaws] in
/-- After `Row.Program.untransfer`, every entry of the relative list has the identity transfer. -/
theorem relList_transfer (k : Fin n) (κ : ι) :
    (relList a o e j (fun t => (A t).untransfer) c k).Q.matrix κ = 1 :=
  identity_passive_matrix κ

end Rows

end

end SectionConjecture.LogBound.MarkedWindows
