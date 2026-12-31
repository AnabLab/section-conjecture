import SectionConjecture.LogBound.OperandLetters.CommonBudget
import SectionConjecture.LogBound.OperandLetters.FinitePlans

/-!
# Issue the common-budget terms to the packet

For trmean, Lemma `lem:compile5`, lines 63–65 and 101–106, and
trchoice 351–360; Proof-PrescribedRows §§3–4 and 8. Issue the actual
shared-budget pair on the four ordinary tests, with the independent
arc pair at H. Bound its format before the replica and cloud indices,
and charge the rows of these terms in either order.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.OperandLetters

open OAI.NumberTheory.Transcendence Schanuel
open PeriodBounds PriceRows FullRows Schanuel.Pairing

namespace Five

variable (W : Five)

/-- The two terms actually issued at a test. The H alphabet remains
independent of the common point and reference alphabet. -/
def sharedProgram (R : ℝ) (t : Test) : Σ α : Type, Term α × Term α :=
  if t = .H then
    ⟨W.arc.α, W.arc.pair.term R false, W.arc.pair.term R true⟩
  else
    ⟨W.common.α, (W.commonPair t).term R false, (W.commonPair t).term R true⟩

/-- The format bound counts the terms before counting marked windows. -/
def sharedLetters (t : Test) : ℕ :=
  if t = .H then W.arc.pair.letters else (W.commonPair t).letters

/-- The original arc pair is issued without a change of budget. -/
theorem sharedProgram_H (R : ℝ) :
    W.sharedProgram R .H =
      ⟨W.arc.α, W.arc.pair.term R false, W.arc.pair.term R true⟩ :=
  ite_eq_left rfl

/-- The four ordinary tests use the shared budget and their own reference. -/
theorem sharedProgram_common (R : ℝ) {t : Test} (ht : t ≠ .H) :
    W.sharedProgram R t =
      ⟨W.common.α, (W.commonPair t).term R false, (W.commonPair t).term R true⟩ :=
  ite_eq_right ht

/-- Equality of the packaged left terms includes equality of their alphabets. -/
theorem sharedProgram_left (R : ℝ) {t : Test} (ht : t ≠ .H) :
    (⟨(W.sharedProgram R t).1, (W.sharedProgram R t).2.1⟩ : Σ α : Type, Term α) =
      ⟨(W.sharedProgram R .F).1, (W.sharedProgram R .F).2.1⟩ := by
  let left : (Σ α : Type, Term α × Term α) → Σ α : Type, Term α :=
    fun p => ⟨p.1, p.2.1⟩
  exact (congrArg left (W.sharedProgram_common R ht)).trans
    ((congrArg (fun u : Term W.common.α => (⟨W.common.α, u⟩ : Σ α : Type, Term α))
      (W.commonPair_term_left R t)).trans
        (congrArg left (W.sharedProgram_common R (by decide : Test.F ≠ .H))).symm)

/-- Scaling changes no term sizes, including at the independently designed H test. -/
theorem sharedProgram_size {R : ℝ} (hR : 0 < R) (t : Test) :
    (W.sharedProgram R t).2.1.size + (W.sharedProgram R t).2.2.size ≤ W.sharedLetters t := by
  by_cases ht : t = .H
  · subst t
    exact (congrArg (fun p : Σ α : Type, Term α × Term α => p.2.1.size + p.2.2.size)
      (W.sharedProgram_H R)).le.trans (W.arc.pair.row_format.choose_spec R hR false).1.le
  · rw [sharedLetters, ite_eq_right ht]
    exact (congrArg (fun p : Σ α : Type, Term α × Term α => p.2.1.size + p.2.2.size)
      (W.sharedProgram_common R ht)).le.trans
        ((W.commonPair t).row_format.choose_spec R hR false).1.le

end Five

namespace Prescriptions

variable {h d : ℕ} {A : Type} [Fintype A] (P : Prescriptions h d A)

/-- A bound for the new terms, taken over the finite format before any signal. -/
def sharedLimit : ℕ :=
  Finset.univ.sup fun z : Request h d × A × Test =>
    (P.five z.1 z.2.1).sharedLetters z.2.2

/-- Each test's new format fits the packet's common bound. -/
theorem sharedLetters_le (ν : Request h d) (y : A) (t : Test) :
    (P.five ν y).sharedLetters t ≤ P.sharedLimit :=
  Finset.le_sup (f := fun z : Request h d × A × Test =>
    (P.five z.1 z.2.1).sharedLetters z.2.2) (Finset.mem_univ (ν, y, t))

/-- Issue the shared-budget instruction without changing the delay or
the number of marked lifts. The size bound sees neither multiplicity. -/
def sharedTerms (delay : ℕ → ℕ) {k : ℝ} (hk : 1 < k) : ProgramTerms h d A where
  delay := delay
  marks j ν y := P.lifts * P.copies j ν y
  pair _ j ν y t := (P.five ν y).sharedProgram (signal k j) t
  limit := P.sharedLimit
  bound _ j ν y t := ((P.five ν y).sharedProgram_size (signal_pos hk j) t).trans
    (P.sharedLetters_le ν y t)

variable (delay : ℕ → ℕ) {k : ℝ} (hk : 1 < k)
    (b j : ℕ) (ν : Request h d) (y : A)

/-- The issued terms retain their request, alternative and actual signal. -/
theorem sharedTerms_pair (t : Test) :
    (P.sharedTerms delay hk).pair b j ν y t = (P.five ν y).sharedProgram (signal k j) t := rfl

/-- The actual packet shares its complete left instruction on all common tests. -/
theorem sharedTerms_left {t : Test} (ht : t ≠ .H) :
    (⟨((P.sharedTerms delay hk).pair b j ν y t).1,
      ((P.sharedTerms delay hk).pair b j ν y t).2.1⟩ : Σ α : Type, Term α) =
      ⟨((P.sharedTerms delay hk).pair b j ν y .F).1,
        ((P.sharedTerms delay hk).pair b j ν y .F).2.1⟩ :=
  (P.five ν y).sharedProgram_left (signal k j) ht

/-- The number of lifts and sheets is independent of the compilation budget. -/
theorem sharedTerms_marks :
    ((P.sharedTerms delay hk).marks j ν y : ℕ) =
      (P.lifts : ℕ) * (P.copies j ν y : ℕ) := rfl

/-- The common tests are priced by the rows of the shared-budget terms. -/
theorem sharedTerms_rows_common {t : Test} (ht : t ≠ .H) :
    ((P.five ν y).commonPair t).rowCount =
      ((P.sharedTerms delay hk).rows b j ν y t : ℕ) :=
  (((P.five ν y).commonPair t).program (P.sharedTerms delay hk) b j ν y t
    (signal_pos hk j) false ((P.five ν y).sharedProgram_common _ ht)).2

/-- The H price still counts its own independent arc instruction. -/
theorem sharedTerms_rows_H :
    (P.five ν y).arc.pair.rowCount = ((P.sharedTerms delay hk).rows b j ν y .H : ℕ) :=
  ((P.five ν y).arc.pair.program (P.sharedTerms delay hk) b j ν y .H
    (signal_pos hk j) false ((P.five ν y).sharedProgram_H _)).2

/-- Reversing either ordinary reading retains its exact registered row charge. -/
theorem sharedTerms_ordered_common {t : Test} (ht : t ≠ .H) (dir : Bool) :
    let B := (P.five ν y).commonPair t
    Fintype.card (Rows (B.term (signal k j) dir) (B.term (signal k j) (!dir))) =
      ((P.sharedTerms delay hk).rows b j ν y t : ℕ) :=
  (((P.five ν y).commonPair t).row_format.choose_spec _ (signal_pos hk j) dir).2.1.trans
    (P.sharedTerms_rows_common delay hk b j ν y ht)

/-- The two orders at H also have the original arc pair's exact charge. -/
theorem sharedTerms_ordered_H (dir : Bool) :
    let B := (P.five ν y).arc.pair
    Fintype.card (Rows (B.term (signal k j) dir) (B.term (signal k j) (!dir))) =
      ((P.sharedTerms delay hk).rows b j ν y .H : ℕ) :=
  ((P.five ν y).arc.pair.row_format.choose_spec _ (signal_pos hk j) dir).2.1.trans
    (P.sharedTerms_rows_H delay hk b j ν y)

end Prescriptions

end SectionConjecture.LogBound.OperandLetters
