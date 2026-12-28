import SectionConjecture.LogBound.SeedEstimates.FixedPayment

/-!
# The moving program depends only on the finite frame actions

Keep the whole sample, including anchor feeds and repeated bins,
when choosing different lifts of the same finite permutations.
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

/-- Lifts with the same finite action in every occupied bin
give the same moving program, including its source feeds. -/
theorem reframe_binShift_eq
    (d d' : ∀ b (g : Bin v.R b), Occupied v.p b g → GL (ι b) ℤ_[2])
    (h : ∀ b (g : Bin v.R b) (ho : Occupied v.p b g),
      reduceP g.r (d b g ho) = reduceP g.r (d' b g ho)) :
    v.reframe (v.binShift d) = v.reframe (v.binShift d') := by
  classical
  have same (b : B) (K : Region) (q : v.R b K.len) :
      renameP K (v.binShift d b K q) = renameP K (v.binShift d' b K q) := by
    by_cases ho : Occupied v.p b ⟨K, q⟩
    · simp only [binShift, dif_pos ho]
      exact congrArg (DigitWindows.ccontraAdd _) (h b ⟨K, q⟩ ho)
    · simp only [binShift, dif_neg ho]
  have feeds (j : v.m.src.J) :
      M5.FrameReset.change (v.binShift d) (v.m.src.feed j) =
        M5.FrameReset.change (v.binShift d') (v.m.src.feed j) := by
    cases v.m.src.feed j with
    | anchor => rfl
    | seed b K q e => simp only [M5.FrameReset.change, same b K q]
  exact congrArg (fun feed : ∀ j, Feed ι v.R (v.m.src.X j) =>
    { v with m := ⟨{ v.m.src with feed := feed }, v.m.pat⟩ }) (funext feeds)

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Moving
