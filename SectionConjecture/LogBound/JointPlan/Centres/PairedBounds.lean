import SectionConjecture.LogBound.JointPlan.Centres.AdaptedDisplays
import SectionConjecture.LogBound.JointPlan.Centres.OutputInverses

/-!
# Conversion on the selected common display

Trrank 185–227 and 268–287. The common scalar conversion has its own
allowance before adapting the flags. The active display takes the maximum
of this allowance and the cost of the chosen ordinary basis. Keep the
original moving weights and both allowances on the chosen matrices.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.JointPlan.Centres

open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows
open OAI.AlgebraicGeometry.ZilberPink Nonstandard Grid ValuedLattice
open FlagInterpolation MarkedWires Restriction MeasuredFlags
open scoped Alphabet

variable {W I X O : FI} {h d R : ℕ} {b : CentralBand} {H : Ranks.Hodge h d R}
  {A : HodgeData (systems W h d R I X O).shape H}
  {k n w : ℕ} {s C energy B D : ℝ}
  {c a : WireSide W h d R b} {μ ν : W.α → ℝ}
  {p : Location A false} {p' : Location A true} {F : Extension p} {G : Extension p'}

/-- Both the basis cost and the conversion allowance are included in
the active bound. Only the common location needs this estimate. -/
theorem Conversion.on_display (hF : Conversion F B) (c : WireSide W h d R b)
    (energy : ℝ) (w : ℕ) {M : WireSide.Matrices W I X O h d R} (hB : B ≤ M.allowance) :
    Conversion F (c.display A energy w M).activeBound :=
  hF.mono (hB.trans (le_max_left M.allowance M.first.cost))

namespace WireSide.BlockBases

variable {Q Q' : BlockBases (systems W h d R I X O)}

/-- Install the common conversion allowance or take zero on the arc.
The two ordinary bases and the cut tests are independent of this choice. -/
theorem Frames.withAllowance {arc : Bool}
    (t : Q.Frames c w A arc μ energy B k s C n) (hD : D ≤ Real.exp (C * (k : ℝ) ^ s)) :
    Q.Frames c w A arc μ energy D k s C n :=
  ⟨t.cuts, t.marker, t.active, t.dormant, hD, t.first, t.second⟩

/-- Use the same pair of matrices for conversion, both full block
decompositions and the bounds in moving coordinates. The extra input to
the paired frame calculation is conversion at the common allowance. -/
theorem paired_conversion (hk : 2 ≤ k) (hs : 1 / 2 ≤ s)
    (q : Q.Readings c F) (q' : Q'.Readings a G)
    (t : Q.Frames c w A false μ energy B k s C n)
    (t' : Q'.Frames a w A true ν energy D k s C n)
    (hF : Conversion F B)
    (e : c.source.forgotten.α ≃ a.source.forgotten.α)
    (hm : ∀ j, c.forgotten j = a.forgotten (e j))
    (hf : ∀ r, Module.finrank ℂ (c.forgottenTape Q.moving r) =
      Module.finrank ℂ (a.forgottenTape Q'.moving r))
    (hg : ∀ r, Module.finrank ℂ (c.forgottenTape Q.dormantMoving r) =
      Module.finrank ℂ (a.forgottenTape Q'.dormantMoving r)) :
    ∃ M N : Matrices W I X O h d R,
      let z := LiftMatrices.mk H A M N
      Q.Presents M ∧ Q'.Presents N ∧
      M.moving = μ ∧ N.moving = ν ∧ M.allowance = B ∧ N.allowance = D ∧
      (z.mainDisplay c energy w).marker = Basis.listMarker A energy μ ∧
      (z.arcDisplay a energy w).marker = Basis.listMarker A energy ν ∧
      Conversion F (z.mainDisplay c energy w).activeBound ∧
      c.Blocks F w M ∧ a.Blocks G w N ∧ c.sameKernel a w M N ∧
      z.Valid c a energy w k s (Display.activeConstant C b.radius)
        (Display.dormantPower b.radius n) := by
  obtain ⟨M, N, hp, hp', hu, hv, hb, hd, hc, ha, hker, hvalid⟩ :=
    paired hk hs q q' t t' e hm hf hg
  exact ⟨M, N, hp, hp', hu, hv, hb, hd, congrArg (Basis.listMarker A energy) hu,
    congrArg (Basis.listMarker A energy) hv, hF.on_display c energy w hb.ge,
    hc, ha, hker, hvalid⟩

end WireSide.BlockBases
end SectionConjecture.LogBound.JointPlan.Centres
