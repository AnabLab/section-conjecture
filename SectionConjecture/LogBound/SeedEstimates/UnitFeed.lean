import SectionConjecture.LogBound.SeedEstimates.BinReduction

/-!
# The normalized source of the H program

Trmark 298–332. The changes at the initial vertices are trivial at
the issued precision. Each feed keeps its original source, including
repeated visits and anchors. The last action remains on the output.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Moving

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds HodgeBounds Transport PeriodCalibration VolumeComparison
open DiagramBounds FourierGates HodgeState Matrix Schanuel Circuit
open Presentation CAT Seating Arena SeedCompilation Wire.Letters
open scoped Grid Alphabet Real

variable {B : Type} [Fintype B] {ι : B → Type} [∀ b, DecidableEq (ι b)]
    [∀ b, Fintype (ι b)] {k J ε : ℝ} (v : Moving ι k J ε)

/-- The finite action determines the entire feed. This includes anchors
and bins outside the occupied part of the plan. -/
theorem source_trivial
    (d : ∀ b (g : Bin v.R b), Occupied v.p b g → GL (ι b) ℤ_[2])
    (h : ∀ b (g : Bin v.R b) (ho : Occupied v.p b g), reduceP g.r (d b g ho) = 1) :
    M5.FrameReset.sample (v.binShift d) v.m = v.m := by
  classical
  have same (b : B) (K : Region) (q : v.R b K.len) :
      reduceP K (v.binShift d b K q) = 1 := by
    by_cases ho : Occupied v.p b ⟨K, q⟩
    · simp only [binShift, dite_eq_left ho]
      exact h b ⟨K, q⟩ ho
    · simp only [binShift, dite_eq_right ho, map_one]
  have feeds (j : v.m.src.J) :
      M5.FrameReset.change (v.binShift d) (v.m.src.feed j) = v.m.src.feed j := by
    cases v.m.src.feed j with
    | anchor => rfl
    | seed b K q e =>
      simp only [M5.FrameReset.change]
      apply congrArg (Feed.seed (I := ι) (R := v.R) (X := v.m.src.X j) b K q)
      apply AddEquiv.ext
      intro x
      simp only [AddEquiv.trans_apply, renameP, same, DigitWindows.ccontraAdd_apply, map_one,
        Equiv.Perm.one_apply]
  exact congrArg (fun feed : ∀ j, Feed ι v.R (v.m.src.X j) =>
    (⟨{ v.m.src with feed := feed }, v.m.pat⟩ : SampleProduct ι v.R v.Y)) (funext feeds)

/-- A trivial change on each occupied bin leaves the entire program fixed.
Lifts of the finite identity matrices need not be identity matrices. -/
theorem reframe_trivial
    (d : ∀ b (g : Bin v.R b), Occupied v.p b g → GL (ι b) ℤ_[2])
    (h : ∀ b (g : Bin v.R b) (ho : Occupied v.p b g), reduceP g.r (d b g ho) = 1) :
    v.reframe (v.binShift d) = v :=
  congrArg (fun m : SampleProduct ι v.R v.Y =>
    ({ v with m := m } : Moving ι k J ε)) (v.source_trivial d h)

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Moving
