import SectionConjecture.LogBound.SeedEstimates.BinReduction

/-!
# The actual feeds at a normalized start

Trmark 194–211 and 298–318. The lift used at an occupied bin can be
nontrivial even when the ticket step is the identity. Check its action
on every feed of the original sample, including anchors and repeated bins.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Moving

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds HodgeBounds Transport PeriodCalibration VolumeComparison
open DiagramBounds FourierGates HodgeState Matrix Schanuel Circuit
open Presentation CAT Seating Arena SeedCompilation Wire.Letters
open scoped Grid Alphabet

variable {B : Type} [Fintype B] {ι : B → Type} [∀ b, DecidableEq (ι b)]
    [∀ b, Fintype (ι b)] {k J ε : ℝ} (v : Moving ι k J ε)

/-- A trivial finite transition leaves the entire issued program unchanged. -/
theorem reframe_binShift_one
    (d : ∀ b (g : Bin v.R b), Occupied v.p b g → GL (ι b) ℤ_[2])
    (h : ∀ b (g : Bin v.R b) (ho : Occupied v.p b g), reduceP g.r (d b g ho) = 1) :
    v.reframe (v.binShift d) = v := by
  classical
  rw [v.reframe_binShift_eq d (fun _ _ _ => 1) (by
    intro b g ho
    rw [h, map_one])]
  have feeds (j : v.m.src.J) :
      M5.FrameReset.change (v.binShift fun _ _ _ => 1) (v.m.src.feed j) = v.m.src.feed j := by
    cases v.m.src.feed j with
    | anchor => rfl
    | seed b K q e =>
      apply congrArg (Feed.seed (I := ι) (R := v.R) (X := v.m.src.X j) b K q)
      apply AddEquiv.ext
      intro x
      simp [binShift, renameP, DigitWindows.ccontraAdd_apply]
  exact congrArg (fun feed : ∀ j, Feed ι v.R (v.m.src.X j) =>
    { v with m := ⟨{ v.m.src with feed := feed }, v.m.pat⟩ }) (funext feeds)

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Moving
