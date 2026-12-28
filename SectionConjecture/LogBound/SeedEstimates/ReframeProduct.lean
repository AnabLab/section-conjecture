import SectionConjecture.LogBound.SeedEstimates.FixedPayment

/-!
# Successive home and ticket changes on the issued bins

Trwindow 92–116 and trmark 205–220. Transport the central page from
its diagonal home, then use the finite change prescribed at the ticket.
The order is fixed by the left action on the formal sheets.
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

/-- The same feed is relabelled twice, including repeated uses of a bin.
On an unused bin both changes are the identity. -/
theorem reframe_binShift_mul
    (d₀ d : ∀ b (g : Bin v.R b), Occupied v.p b g → GL (ι b) ℤ_[2]) :
    let c := v.reframe (v.binShift d₀)
    c.reframe (c.binShift d) =
      v.reframe (v.binShift fun b g h => d₀ b g h * d b g h) := by
  classical
  intro c
  have shifts (b : B) (K : Region) (q : v.R b K.len) :
      v.binShift (fun b g h => d₀ b g h * d b g h) b K q =
        v.binShift d₀ b K q * v.binShift d b K q := by
    by_cases h : Occupied v.p b ⟨K, q⟩
    · simp only [binShift, dif_pos h]
    · simp only [binShift, dif_neg h, mul_one]
  have feeds (j : v.m.src.J) :
      M5.FrameReset.change (v.binShift d)
          (M5.FrameReset.change (v.binShift d₀) (v.m.src.feed j)) =
        M5.FrameReset.change (v.binShift fun b g h => d₀ b g h * d b g h)
          (v.m.src.feed j) := by
    cases v.m.src.feed j with
    | anchor => rfl
    | seed b K q e =>
      simp only [M5.FrameReset.change]
      apply congrArg (Feed.seed (I := ι) (R := v.R) (X := v.m.src.X j) b K q)
      apply AddEquiv.ext
      intro x
      simp only [AddEquiv.trans_apply, shifts, renameP, map_mul,
        DigitWindows.ccontraAdd_apply, Equiv.Perm.mul_apply]
  exact congrArg (fun feed : ∀ j, Feed ι v.R (v.m.src.X j) =>
    { v with m := ⟨{ v.m.src with feed := feed }, v.m.pat⟩ }) (funext feeds)

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Moving
