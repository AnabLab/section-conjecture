import SectionConjecture.LogBound.JointPlan.Centres.MovingInput

/-!
# Identifications of the moving disk: the cap and the central case

Part of #2721. Two of the identifications listed for the descent of the moving disk
(`DiskDescent.eventually_spec`) are settled here.

* **I4, the cap.** The grid temperature is `rig = ☆ScaleCap = ☆[1/4, 3/4]`, fixed in OAI, so
  nothing has to be chosen first. The cap of `MovingInput.spec` is `diskCap = ☆[0, 1/2]`. It
  has `diskCap.lo = 0` and `diskCap.width = rig.width`. The standard temperature of the
  ordinary `SpecAt` is the constant `T = ScaleCap.width = 1/2`, the width of
  `ProbeProducts.movingTarget_caps`. The recast in the centre bound is the shift by
  `diskCap.lo - rig.lo = -1/4 = -ScaleCap.l`, the shift of `ProbeProducts.movingTarget`.
* **I10, the probe representative.** `rep_probe_central`: if the central case of the disk
  has exactly the flags and the markers of the probe, then the band of the probe represents its
  measurement. This is `hm` of `MovingInput.disk` for `g = 1`, with no comparison of cases.
  The hypotheses are the seed-dependent identification `CentralDisplay`: the central case
  carries the moving block of the installed display.
-/

namespace SectionConjecture.LogBound.JointPlan.DiskCentre

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence Groups PeriodBounds
open Nonstandard Grid Availability Wire Wire.Register
open FlagInterpolation hiding ht Maps

/-- The standard cap `[0, ScaleCap.width]` of the moving disk. -/
def diskTherm : Therm := ⟨0, ScaleCap.width, by norm_num [ScaleCap, Therm.width]⟩

/-- **I4.** The cap of the moving disk: the transferred `[0, ScaleCap.width]`. -/
abbrev diskCap [M : World] : Temp := ☆diskTherm

/-- The cap of the moving disk starts at zero. -/
theorem diskCap_lo : ∀ᵂ M, diskCap.lo = 0 := by
  eventually M => transfer; rfl

/-- The cap of the moving disk has the width of the grid temperature `rig = ☆ScaleCap`
(the field `width` of `MovingInput`). -/
theorem diskCap_width : ∀ᵂ M, diskCap.width = rig.width := by
  eventually M => transfer; simp [diskTherm, Therm.width]

/-- The width of the cap is the transferred standard temperature `ScaleCap.width = 1/2` of
the ordinary `SpecAt` (`T` of `DiskDescent.StageSpec`). -/
theorem diskCap_width_eq : ∀ᵂ M, diskCap.width = 1 / 2 := by
  eventually M => transfer; simpa [diskTherm, Therm.width] using rig_width

/-- The lower end of the grid temperature is `ScaleCap.l = 1/4`, so the recast to the cap of
the disk is the shift by `-ScaleCap.l` of `ProbeProducts.movingTarget`. -/
theorem rig_lo : ∀ᵂ M, rig.lo = 1 / 4 := by
  eventually M => transfer; rfl

/-- **I10, seed-dependent part.** The central case `X` of the moving disk carries exactly the
flags `F, G` and the markers `w` of the probe: for the actual seed, the moving block of the
installed display (`ProbeProducts.LongBlocks.Reads`). -/
structure CentralDisplay [M : World] [Arith M] [BandRules M] {I : Type} [FrameIx I] [Fintype I]
    [DecidableEq I] (k : ★ ℝ) (X : Case I) (F G : iFlt ℂ I) (w : iVec ℝ I) : Prop where
  active : X.F = asFlt ℂ I F
  dormant : X.G = asFlt ℂ I G
  markers : Active.Markers k X (fun j => st (asVec ℝ I w j))

/-- **I10.** The representative `hm` of `MovingInput.disk` for `g = 1`: when the central case
carries the flags and markers of the probe (`CentralDisplay`), the band of the probe on the
same grid represents its measurement (`ProbeState.rep_probe`). -/
theorem rep_probe_central (P : ℕ) : ∀ᵂ M, ∀ [Arith M] [BandRules M] (I : Type) [FrameIx I]
    [DecidableEq I] [Fintype I] {k β : ★ ℝ} {a : ★ Arena} {c : ℕ} (m : GridSystem k a c)
    (h : m.Generic β) (W : Sheet a) (F G : iFlt ℂ I) (w : iVec ℝ I) (J : Band)
    {X : Case I} {Q : ℕ},
    (∀ j, Grid.In P j → m.Sound (I := Unit) (cellAt W j) (m.node j)) →
    ☆(Fits P F) → ☆(Fits P G) → (∀ j, |asVec ℝ I w j| ≤ P) →
    CentralDisplay k X F G w → X.Costs k Q →
    m.toRegisterModel.Rep ((ProbeState.probeAt W P k β F G w).band J)
      (untwist 1 ((Active.measure m h).run J X)) := by
  eventually M =>
  intro _ _ I _ _ _ k β a c m h W F G w J X Q sound hF hG hw hX hc
  rw [untwist_one]
  exact ‡(ProbeState.rep_probe P) I m h W F G w J sound hF hG hw hX.active hX.dormant hX.markers
    (fun _ => rfl) hc

end
end SectionConjecture.LogBound.JointPlan.DiskCentre
