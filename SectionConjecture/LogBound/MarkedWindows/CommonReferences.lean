import SectionConjecture.LogBound.MarkedWindows.LeafRows
import SectionConjecture.LogBound.OperandLetters.Five

/-!
# Install the references without changing the common seed

For trmark 299–301, trwindow 209–221, and Proof-TemplateProducts §§1–2 and 6.
The left tree uses only moving leaves. Install the reference points of each
test and their identity gates while retaining the existing rows, arrays,
resets and seeds. In particular no new choice of reference changes the
arithmetic operand already fixed by the common marking.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.MarkedWindows

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid ValuedLattice DigitWindows Groups
open scoped Alphabet
open Filter Topology
open Flags DigitBlocks ScalarCopy Ranks Realization

variable {h d : ℕ}

open MarkedWires ShortTranslations
open FlagChanges
open OAI.NumberTheory.Transcendence.PadicSchanuel
variable {K : Region} {Z : Systems} {S : Polylogarithm.Shape}

open PolyAction PolynomialFrames
variable {I : Type} [Fintype I] [DecidableEq I] {d₀ : ℕ}

open Matrix RegisterMatch JointFlags NominatedFrames TorusCovariance
open scoped Classical
attribute [local instance] TorusCovariance.Run.fin TorusCovariance.Run.dec Lifts.finite

open TerminalFrames LocalWeights
variable [HasFullValueGroup]
    {b : RegisterMatch.Layout Z S I d₀} {i : S.Q} {C : b.shape.Code}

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

attribute [local instance] Row.ne EndpointFlags.Paths.group

variable [OperatorBounds]

local instance : ValuedLatticeLaws := PadicSchanuel.ValuedLatticeTheory.holds.sound

omit [OperatorBounds] in
private theorem referencesCatAt (V : ValuedEnvironment ℕ) (Y : Reg ℕ) :
    CAT.Space (ValuedOriginComponent V Y) := inferInstance

local instance {β : ChargeScale ℕ} {s : ℕ → Side} {p : ∀ j, NonarchimedeanPrice ℂ (β.t j)}
    {Xc : Type} [PseudoMetricSpace Xc] {P : ℕ} [NeZero P]
    (a : Row b K C i h d P (β.envₚ s p) Xc) :
    CAT.Space (ValuedOriginComponent (β.envₚ s p) ((belt P a.m).prod (active a.run))) :=
  referencesCatAt _ _

variable {Lf : Lifts h d} {i₀ : ℕ} {P : ℕ} [NeZero P] {β : ChargeScale ℕ} {s : ℕ → Side}
    {p : ∀ j, NonarchimedeanPrice ℂ (β.t j)} {Xc : Type} [PseudoMetricSpace Xc]
    {Rg : Ingress Z K h d} {nr lp : ℕ} {τp : ℕ → ℕ}

open OperandLetters

namespace LeafRows

variable (B : Design) (F : LeafRows Lf i₀ b K C i P β s p Xc Rg nr lp τp (B.I ⊕ B.J))
    (hE : F.E false = B.E false)
    (x : ∀ γ (j : Fin F.c), B.J → (F.row γ j).full)

/-- Install a test's reference tree and points on the same marked rows.
Only the reference half of the gates and points changes. The left tree
ignores that half, so the existing array and seed remain valid. -/
def withReference : LeafRows Lf i₀ b K C i P β s p Xc Rg nr lp τp (B.I ⊕ B.J) :=
  { F with
    E := B.E
    U := fun γ j => Sum.elim (fun l => F.U γ j (.inl l)) (fun _ => Gate.identity _ _)
    point := fun γ j => Sum.elim (fun l => F.point γ j (.inl l)) (x γ j)
    array_eq := by
      intro γ j
      rw [F.array_eq, hE, B.internal, B.internal]
      rfl }

/-- Installing references retains the original row, including its seed. -/
@[simp]
theorem withReference_row (γ : Lf.Γ i₀) (j : Fin F.c) :
    (withReference B F hE x).row γ j = F.row γ j := rfl

/-- The original array is retained, independently of the reference points. -/
@[simp]
theorem withReference_array (γ : Lf.Γ i₀) (j : Fin F.c) :
    (withReference B F hE x).array γ j = F.array γ j := rfl

/-- The original reset is retained, independently of the reference points. -/
@[simp]
theorem withReference_reset (γ : Lf.Γ i₀) (j : Fin F.c) :
    (withReference B F hE x).reset γ j = F.reset γ j := rfl

/-- The numbering by lifts and markings is unchanged. -/
@[simp]
theorem withReference_index : (withReference B F hE x).index = F.index := rfl

/-- The rows in the receiver enumeration are unchanged. -/
@[simp]
theorem withReference_rows : (withReference B F hE x).rows = F.rows := rfl

/-- The seed fixed before choosing the reference is retained exactly. -/
@[simp]
theorem withReference_seed (z : Fin F.M) :
    ((withReference B F hE x).rows z).seed = (F.rows z).seed := rfl

/-- The resets in the receiver enumeration are unchanged. -/
@[simp]
theorem withReference_resets : (withReference B F hE x).resets = F.resets := rfl

/-- The actual moving gate is retained at each marking. -/
@[simp]
theorem withReference_gates_moving (z : Fin F.M) (l : B.I) :
    (withReference B F hE x).gates z (.inl l) = F.gates z (.inl l) := rfl

/-- A reference has the identity gate on the full array. -/
@[simp]
theorem withReference_gates_reference (z : Fin F.M) (j : B.J) :
    (withReference B F hE x).gates z (.inr j) = Gate.identity _ _ := rfl

/-- The actual moving point is retained at each marking. -/
@[simp]
theorem withReference_points_moving (z : Fin F.M) (l : B.I) :
    (withReference B F hE x).points z (.inl l) = F.points z (.inl l) := rfl

/-- The reference point is read with the original marking enumeration. -/
@[simp]
theorem withReference_points_reference (z : Fin F.M) (j : B.J) :
    (withReference B F hE x).points z (.inr j) = x (F.index z).1 (F.index z).2 j := rfl

/-- With the common reset, the input is the original moving tree value.
This equality uses neither the reference tree nor its chosen points. -/
theorem withReference_left_rows {α : Type} {u v : Term α} (z : Fin F.M)
    (A : ((withReference B F hE x).rows z).Program u v)
    (hreset : A.reset = F.resets z) :
    A.left = B.point.value (fun l => (F.gates z (.inl l)).act (F.points z (.inl l))) := by
  have hleft := F.left_rows z A hreset
  rw [hE, B.internal] at hleft
  exact hleft

end LeafRows

namespace LeafRows

variable (W : Five)
    (F : LeafRows Lf i₀ b K C i P β s p Xc Rg nr lp τp (W.common.I ⊕ W.common.J))
    (hE : F.E false = W.common.E false)
    (x : Test → ∀ γ (j : Fin F.c), W.common.J → (F.row γ j).full)

/-- The ordinary tests use their own reference trees and points on one
unchanged family of receiver rows. H uses its separate arc family. -/
def commonReferences (t : Test) :
    LeafRows Lf i₀ b K C i P β s p Xc Rg nr lp τp (W.common.I ⊕ W.common.J) :=
  withReference (W.ordinary t) F hE (x t)

/-- Every ordinary test retains the same rows and seeds. -/
@[simp]
theorem commonReferences_rows (t : Test) : (commonReferences W F hE x t).rows = F.rows := rfl

/-- Every ordinary test retains the same common reset. -/
@[simp]
theorem commonReferences_resets (t : Test) :
    (commonReferences W F hE x t).resets = F.resets := rfl

/-- Every ordinary test retains the same internal array. -/
@[simp]
theorem commonReferences_array (t : Test) (γ : Lf.Γ i₀) (j : Fin F.c) :
    (commonReferences W F hE x t).array γ j = F.array γ j := rfl

/-- All ordinary left inputs are values of the original moving leaves.
The issued terms and the references may vary with the test. -/
theorem commonReferences_left_rows (t : Test) {α : Type} {u v : Term α} (z : Fin F.M)
    (A : ((commonReferences W F hE x t).rows z).Program u v)
    (hreset : A.reset = F.resets z) :
    A.left = W.common.point.value (fun l => (F.gates z (.inl l)).act (F.points z (.inl l))) :=
  withReference_left_rows (W.ordinary t) F hE (x t) z A hreset

/-- Two ordinary programs with the common reset have the same left
input, even when their terms, alphabets and references differ. -/
theorem commonReferences_left_eq (t t' : Test) {α α' : Type}
    {u v : Term α} {u' v' : Term α'} (z : Fin F.M)
    (A : ((commonReferences W F hE x t).rows z).Program u v)
    (A' : ((commonReferences W F hE x t').rows z).Program u' v')
    (hreset : A.reset = F.resets z) (hreset' : A'.reset = F.resets z) :
    A.left = A'.left :=
  (commonReferences_left_rows W F hE x t z A hreset).trans
    (commonReferences_left_rows W F hE x t' z A' hreset').symm

end LeafRows

end

end SectionConjecture.LogBound.MarkedWindows
