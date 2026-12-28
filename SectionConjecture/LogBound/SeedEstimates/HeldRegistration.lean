import SectionConjecture.LogBound.JointPlan.Centres.HeldMovement
import SectionConjecture.LogBound.JointPlan.Centres.OriginalDisplay
import SectionConjecture.LogBound.SeedEstimates.HeldConclusion
import SectionConjecture.LogBound.SeedEstimates.WindowPathChange

/-!
# Physical readings of the registered displays

The two bounds on a retained row already include the reading of its
nominated blocks. Use them on that row, with the same terminal jet
and the same displacement estimates. The matrices witnessing the grid
source also carry the two scalar tests.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Bare.Window

open OAI.AlgebraicGeometry.ZilberPink Availability
open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows Matrix
open MarkedSystems FormalFlags FlagInterpolation MarkedWires
open JointPlan.Centres JointPlan.ProbeProducts Restriction WireSide FactorialColumns
open PolynomialCopies (entries modelTape)
open scoped Alphabet

variable {S V ι : Type} [CommRing S] [Tangent.Current] [Finite ι]
    {D : Bare S V ι} {plan : Plan D.φ D.root.n D.root.shot D.root.flag}
    (win : D.Window plan) {I X O : FI} {h d R : ℕ}

variable {H : Ranks.Hodge h d R} {A : HodgeData (Restriction.systems D.root.n h d R I X O).shape H} {side : Bool}
    {M : WireSide.Matrices D.root.n I X O h d R} {v : V}
    {display : Display (Restriction.systems D.root.n h d R I X O).shape} {rate bound k x : ℝ}
    {p : Location A side} {j : Fin R} {y : A.outputVariables.α → ℂˣ}
    {Y : A.outputVariables.α → ℂ} {u f : A.outputVariables.α}
    {hR : 1 < R} {anchor : Fin h} {scale : ℂ}

set_option maxHeartbeats 400000 in
/-- One physical source for the moving probe, both ambient comparisons
and both membership tests on the original packed variables. -/
def HeldRegistration (v : V) (raw : RawBlocks M)
    (display : Display (Restriction.systems D.root.n h d R I X O).shape)
    (rate bound k x : ℝ) (p : Location A side) (j : Fin R)
    (y : A.outputVariables.α → ℂˣ) (Y : A.outputVariables.α → ℂ)
    (u f : A.outputVariables.α) (hR : 1 < R) (anchor : Fin h) (scale : ℂ) : Prop :=
  ∃ (N : WireSide.Matrices D.root.n I X O h d R) (z : RawBlocks N), win.Source v N ∧
    HeldMovement rate bound x raw.activeMoving raw.dormantMoving z.activeMoving z.dormantMoving ∧
    N.moving = M.moving ∧ N.allowance = M.allowance ∧
    PaidColumns (1 + 4 * (2 * R - 1)) k x display.active N.first.tape ∧
    PaidColumns (1 + 4 * (2 * R - 1)) k x display.dormant N.second.tape ∧
    ∀ (l : ℤ) (w : D.root.n.α → ℂ) (c : Coeff h d R → ℂ) (i : I.α → ℂ)
      (t : Bool → ℂ) (r s : Bool → X.α → ℂ) (o : Bool → O.α → ℂ),
      let shape := scalarShape A hR anchor
      let a := entries shape hR anchor (pairInputs i t r s) (copyInputs c)
        (pairOutputs A hR anchor (scale • o))
      let lifts := taylorLifts p j tatePeriodUnit y Y u f hR anchor
      (ambientPairAt (W := D.root.n) N.first.tape l w c i t r s o ↔
        w ∈ z.activeMoving l ∧ a ∈ modelTape shape hR anchor (I := Request h d) Y (scale • lifts) l) ∧
      (ambientPairAt (W := D.root.n) N.second.tape l w c i t r s o ↔
        w ∈ z.dormantMoving l ∧
          a ∈ translationTape (PolynomialCopies.model shape hR anchor (Request h d)) Y l)

variable {win} in
/-- The row hypothesis of the represented grid. -/
theorem HeldRegistration.grid {raw : RawBlocks M}
    (r : win.HeldRegistration (A := A) v raw display rate bound k x p j y Y u f hR anchor scale) :
    ∃ (N : WireSide.Matrices D.root.n I X O h d R) (z : RawBlocks N), win.Source v N ∧
      HeldMovement rate bound x raw.activeMoving raw.dormantMoving z.activeMoving z.dormantMoving := by
  obtain ⟨N, z, src, move, _⟩ := r
  exact ⟨N, z, src, move⟩

set_option maxHeartbeats 400000 in
/-- The Hodge data of the display need not be transported across the
heterogeneous equality with the record used for the scalar equation. -/
theorem held_registration (hs : win.Specializes) (raw : RawBlocks M)
    {H₀ : Ranks.Hodge h d R} {A₀ : HodgeData (Restriction.systems D.root.n h d R I X O).shape H₀}
    {energy : ℝ} {radius : ℕ}
    (fits : FullLift.bounded radius (LongBlocks.ofRaw A₀ energy raw) display)
    {P Q : Tape ℂ D.root.n.α} (land : win.Lands v P Q)
    (move : HeldMovement rate bound x raw.activeMoving raw.dormantMoving P Q)
    (record : ReadRecordAt (A := A) p j y Y u f hR anchor scale k x M P Q) :
    win.HeldRegistration (A := A) v raw display rate bound k x p j y Y u f hR anchor scale := by
  obtain ⟨N, z, src, weights, allowance, act, dorm, _, _, first, second, left, right⟩ :=
    win.held_conclusion (A₀ := A₀) (A := A) hs raw fits.1 land record
  refine ⟨N, z, src, ?_, weights, allowance, left, right, ?_⟩
  · rw [act, dorm]
    exact move
  intro l w c i t r s o shape a lifts
  rw [first, second, act, dorm]
  exact record.2.2 l w c i t r s o

set_option maxHeartbeats 400000 in
/-- Apply the two bounds at the end of `registered_layer` directly to
the last six conclusions of `held_pair`. The arc uses its translated
window, while the display on each side remains the nominated one. -/
theorem held_registrations (hs : win.Specializes) (g : GL D.root.n.α ℂ)
    (tab : Σ z : LiftMatrices D.root.n I X O h d R, RawBlocks z.common × RawBlocks z.arc)
    {radius : ℕ} {energy : ℝ} {left right : Display (Restriction.systems D.root.n h d R I X O).shape}
    (fitB : FullLift.bounded radius (LongBlocks.ofRaw tab.1.data energy tab.2.1) left)
    (fitA : FullLift.bounded radius (LongBlocks.ofRaw tab.1.data energy tab.2.2) right)
    {vb va : V} {Pb Qb Pa Qa : Tape ℂ D.root.n.α}
    (landB : win.Lands vb Pb Qb) (landA : (win.rebase g).Lands va Pa Qa)
    (moveB : HeldMovement rate bound x tab.2.1.activeMoving tab.2.1.dormantMoving Pb Qb)
    (moveA : HeldMovement rate bound x tab.2.2.activeMoving tab.2.2.dormantMoving Pa Qa)
    {pb : Location A false} {pa : Location A true}
    {yb ya : A.outputVariables.α → ℂˣ} {Yb Ya : A.outputVariables.α → ℂ}
    (readB : ReadRecordAt (A := A) pb j yb Yb u f hR anchor scale k x tab.1.common Pb Qb)
    (readA : ReadRecordAt (A := A) pa j ya Ya u f hR anchor scale k x tab.1.arc Pa Qa) :
    win.HeldRegistration (A := A) vb tab.2.1 left rate bound k x pb j yb Yb u f hR anchor scale ∧
    (win.rebase g).HeldRegistration (A := A) va tab.2.2 right rate bound k x
      pa j ya Ya u f hR anchor scale :=
  ⟨win.held_registration (A₀ := tab.1.data) (A := A) hs tab.2.1 fitB landB moveB readB,
    (win.rebase g).held_registration (A₀ := tab.1.data) (A := A)
      (win.rebase_source g hs).1 tab.2.2 fitA landA moveA readA⟩

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Bare.Window
