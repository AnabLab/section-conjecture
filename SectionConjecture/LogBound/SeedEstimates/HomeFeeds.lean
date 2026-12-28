import SectionConjecture.LogBound.SeedEstimates.RegisteredDisk

/-!
# Compare the home change only at the feeds of the measured sample

Trwindow 92–116 and trmark 189–220. The fixed program records a change
on the home feeds. The observed return supplies two integral factors.
On each occupied bin that the home reads, compare the full product
with the prescribed change followed by the ticket. Cancellation in
the finite group then identifies the central sample on every input.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Moving

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds HodgeBounds Transport PeriodCalibration VolumeComparison
open DiagramBounds FourierGates HodgeState Matrix Schanuel Circuit
open Presentation CAT Seating Arena SeedCompilation Wire.Letters RootedSweep
open MarkedCharts Puiseux MovingGates
open scoped Grid Alphabet Real

variable {B : Type} [Fintype B] {ι : B → Type} [∀ b, DecidableEq (ι b)]
    [∀ b, Fintype (ι b)] {k J ε : ℝ} (v : Moving ι k J ε)
    (home : SampleProduct ι v.R v.Y)
    (fixed d₀ : ∀ b (g : Bin v.R b), Occupied v.p b g → GL (ι b) ℤ_[2])

/-- A seed of the home sample reads this bin. The equivalence at that
occurrence can be different from the one at any other occurrence. -/
def ReadsBin (b : B) (g : Bin v.R b) : Prop :=
  ∃ (j : home.src.J) (e : DigitWindows.CTag (ι b) g.r ≃+ home.src.X j),
    home.src.feed j = .seed b g.r g.g e

/-- Equal finite changes on the occupied seed feeds give literally
the same source and pattern. The other feeds impose no condition. -/
theorem sample_on_feeds
    (agree : ∀ b (g : Bin v.R b) (h : Occupied v.p b g), v.ReadsBin home b g →
      reduceP g.r (fixed b g h) = reduceP g.r (d₀ b g h)) :
    M5.FrameReset.sample (v.binShift fixed) home =
      M5.FrameReset.sample (v.binShift d₀) home := by
  classical
  have feeds (j : home.src.J) :
      M5.FrameReset.change (v.binShift fixed) (home.src.feed j) =
        M5.FrameReset.change (v.binShift d₀) (home.src.feed j) := by
    cases hj : home.src.feed j with
    | anchor => rfl
    | seed b K q e =>
      by_cases h : Occupied v.p b ⟨K, q⟩
      · have same : renameP K (fixed b ⟨K, q⟩ h) = renameP K (d₀ b ⟨K, q⟩ h) :=
          congrArg (DigitWindows.ccontraAdd _) (agree b ⟨K, q⟩ h ⟨j, e, hj⟩)
        simp only [M5.FrameReset.change, binShift, dif_pos h, same]
      · simp only [M5.FrameReset.change, binShift, dif_neg h]
  exact congrArg (fun feed : ∀ j, Feed ι v.R (home.src.X j) =>
    (⟨{ home.src with feed := feed }, home.pat⟩ : SampleProduct ι v.R v.Y)) (funext feeds)

variable [Tangent.Current] {N det L : ℕ} {D : ℝ}
    {F : ∀ b, FrameCover (ι b) N det} (t : TicketTable F v.p v.ℓ v.σ)
    {a : ThermalData k} (W : GridW a v.temp)
    (diag : ℂ → ℝ → HodgeState.Flags ι v.R) (arg : Spin → ℝ)
    {d : ∀ b (g : Bin v.R b), Occupied v.p b g → GL (ι b) ℤ_[2]}
    {y : ∀ b (g : Bin v.R b), Occupied v.p b g → Spin → Smooth (ι b)}

set_option maxHeartbeats 400000 in
/-- The circle comparison for disk_at_ticket holds on the entire domain.
The right side of the finite test uses the measured product, whose
reduction is the projection of the nominated shift in RegisteredRow. -/
theorem registered_home
    (issued : v.m = M5.FrameReset.sample (v.binShift fixed) home)
    (rows : ∀ b g h, RegisteredRow v.p F t.wire t.point t.ticket W D L
      (v.marks diag arg) b g h (d₀ b g h) (d b g h) (y b g h))
    (product : ∀ b (g : Bin v.R b) (h : Occupied v.p b g), v.ReadsBin home b g →
      reduceP g.r (fixed b g h) * t.matrix b g h = reduceP g.r (d₀ b g h * d b g h)) :
    v.m = M5.FrameReset.sample (v.binShift d₀) home ∧
      ∀ s α, v.m.sample v.temp.width (v.reads W (v.central diag d₀) s α) =
        home.sample v.temp.width (v.reads W diag s α) := by
  have feeds : v.m = M5.FrameReset.sample (v.binShift d₀) home := by
    refine issued.trans (v.sample_on_feeds home fixed d₀ ?_)
    intro b g h used
    have eq := product b g h used
    rw [map_mul, t.reduction rows b g h, t.reduce_representative] at eq
    exact mul_right_cancel eq
  exact ⟨feeds, v.central_value W diag d₀ home feeds⟩

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Moving
