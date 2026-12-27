import SectionConjecture.LogBound.JointPlan.Centres.DiskSpec
import SectionConjecture.LogBound.Active.Indices

/-!
# Descending the moving disk to ordinary indices

The last step of (G3) on #2721. At a stage, `MovingInput.spec` gives one internal field with the
transferred `SpecAt` for every marking, and its centre near the moving point. If the internal
data are the transfers of standard families at the internal index, this field witnesses, at
that stage, the transfer of the ordinary statement
`∃ y, (∀ ν, SpecAt … (sample ν) y …) ∧ dist (y 0) M ≤ b`. The stage filter then returns it at
almost every ordinary index (`Stage.mem`). The field is chosen before the markings, so a marking
can only fail after the field is fixed.

* `samplesAt`, `StageSpec`: the transferred samples of a marking, and the condition at a stage;
* `stageSpec_of`: `StageSpec` from `IsSpec` for every internal marking (`MovingInput.spec`);
* `test_spec`, `stageSpec_of_test`: the transfer at one stage, both ways;
* `eventually_spec`: almost every ordinary index.
-/

namespace SectionConjecture.LogBound.JointPlan.DiskCentre

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid Wire Wire.Register
open Active Active.Stage
open Filter

section Stage

variable [M : World] {A : ℕ → Arena} {D : ℕ → DigitWindows.PairedData} {N : ℕ → Type}

/-- The transferred samples of one marking at an internal index. -/
@[implicit_reducible] def samplesAt (smp : ∀ j, N j → ℂ → ℝ → A j (D j).X) (i : ★ ℕ)
    (ν : ★ (N i)) : Samples ☆(A i) ☆(D i) :=
  ☆(smp i ν)

/-- At an internal index: one internal field with the transferred `SpecAt` for every internal
marking, and its centre within the transferred bound of the transferred point. -/
def StageSpec (T k S C' ε b : ℕ → ℝ) (sector : ℕ → Set ℝ)
    (smp : ∀ j, N j → ℂ → ℝ → A j (D j).X) (P : ∀ j, A j (D j).X) (i : ★ ℕ) : Prop :=
  ∃ y : Wire.Field ☆(A i) ☆(D i),
    ☆(∀ ν : N i, HodgeBounds.SpecAt (T i) (k i) (S i) (C' i) (ε i) (smp i ν) y (sector i)) ∧
      rd (y 0) ☆(P i) ≤ ☆(b i)

end Stage

/-- `StageSpec` from one field with `IsSpec` for the transferred samples of every internal
marking, as `MovingInput.spec` gives it. -/
theorem stageSpec_of {A : ℕ → Arena} {D : ℕ → DigitWindows.PairedData} {N : ℕ → Type}
    (T k S C' ε b : ℕ → ℝ) (sector : ℕ → Set ℝ) (smp : ∀ j, N j → ℂ → ℝ → A j (D j).X)
    (P : ∀ j, A j (D j).X) :
    ∀ᵂ M, ∀ (i : ★ ℕ) (y : Wire.Field ☆(A i) ☆(D i)),
      (∀ ν : ★ (N i), IsSpec ☆(T i) ☆(k i) ☆(S i) ☆(C' i) ☆(ε i) (samplesAt smp i ν) y
        ☆(sector i)) →
      rd (y 0) ☆(P i) ≤ ☆(b i) → StageSpec T k S C' ε b sector smp P i := by
  eventually M =>
  intro i y hs hd
  refine ⟨y, ?_, hd⟩
  unfold IsSpec samplesAt at hs
  transfer [hs]
  exact hs

/-- At one stage, `StageSpec` is the transfer of the ordinary statement at the internal
index. -/
theorem test_spec {A : ℕ → Arena} {D : ℕ → DigitWindows.PairedData} {N : ℕ → Type}
    (T k S C' ε b : ℕ → ℝ) (sector : ℕ → Set ℝ) (smp : ∀ j, N j → ℂ → ℝ → A j (D j).X)
    (P : ∀ j, A j (D j).X) :
    ∀ᵂ M, ∀ i : ★ ℕ, StageSpec T k S C' ε b sector smp P i →
      test {j | ∃ y : ℂ → A j (D j).X,
        (∀ ν, HodgeBounds.SpecAt (T j) (k j) (S j) (C' j) (ε j) (smp j ν) y (sector j)) ∧
          dist (y 0) (P j) ≤ b j} i := by
  eventually M =>
  intro i ⟨y, hs, hd⟩
  unfold test
  transfer [hs, hd]
  exact ⟨y, hs, hd⟩

/-- `StageSpec` from the transferred test of the ordinary statement: the converse of
`test_spec`. -/
theorem stageSpec_of_test {A : ℕ → Arena} {D : ℕ → DigitWindows.PairedData} {N : ℕ → Type}
    (T k S C' ε b : ℕ → ℝ) (sector : ℕ → Set ℝ) (smp : ∀ j, N j → ℂ → ℝ → A j (D j).X)
    (P : ∀ j, A j (D j).X) :
    ∀ᵂ M, ∀ i : ★ ℕ, test {j | ∃ y : ℂ → A j (D j).X,
        (∀ ν, HodgeBounds.SpecAt (T j) (k j) (S j) (C' j) (ε j) (smp j ν) y (sector j)) ∧
          dist (y 0) (P j) ≤ b j} i →
      StageSpec T k S C' ε b sector smp P i := by
  eventually M =>
  unfold StageSpec test
  transfer
  exact fun _ h => h

/-- Almost every ordinary index: if `StageSpec` holds at almost every stage, then at almost every
ordinary index one ordinary field has `SpecAt` for every marking and its centre within the bound
of the point. -/
theorem eventually_spec {u v : ℕ → ℕ} {c : ℕ} {U : Filter (Stage u v c)}
    (hU : Tendsto Stage.world U World.good) {A : ℕ → Arena} {D : ℕ → DigitWindows.PairedData}
    {N : ℕ → Type} (T k S C' ε b : ℕ → ℝ) (sector : ℕ → Set ℝ)
    (smp : ∀ j, N j → ℂ → ℝ → A j (D j).X) (P : ∀ j, A j (D j).X)
    (h : ∀ᶠ q in U, StageSpec (M := q.world) T k S C' ε b sector smp P q.i) :
    ∀ᶠ j in indices hU, ∃ y : ℂ → A j (D j).X,
      (∀ ν, HodgeBounds.SpecAt (T j) (k j) (S j) (C' j) (ε j) (smp j ν) y (sector j)) ∧
        dist (y 0) (P j) ≤ b j :=
  (mem hU).mpr <| ((hU.eventually (test_spec T k S C' ε b sector smp P)).and h).mono
    fun q hq => hq.1 q.i hq.2

end

end SectionConjecture.LogBound.JointPlan.DiskCentre
