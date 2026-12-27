import SectionConjecture.LogBound.JointPlan.Centres.CentreTarget

/-!
# The representative at the centre of an issued disk

For the same band and marked grid as the issued disk, the near case
has the probe representative relabelled by the inverse dyadic action.
This supplies the representative before shifting by the cap difference.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.ProbeProducts

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows
open Nonstandard Grid ValuedLattice
open scoped Alphabet Schanuel.Circuit
open Active Active.Stage Realization MeasuredFlags ScalarCopy ScalarCopy.Labels
open FlagInterpolation (Fits)
open Centres Centres.WireSide MarkedWires MarkedSystems FormalFlags Jet.PowerFrame Availability
open Wire Wire.Register DiskCentre

/-- A relabelled band of the actual probe represents the untwisted central measurement.
No transfer from an indexed family of long blocks is required. -/
theorem issued_centre (P : ℕ) :
    ∀ᵂ M, ∀ [Arith M] [BandRules M] {I : Type} [FrameIx I] [DecidableEq I] [Fintype I]
      {a : ★ Arena} {k β : ★ℝ} {c : ℕ} (m : GridSystem k a c) (hβ : m.Generic β)
      (W : Sheet a) (F G : iFlt ℂ I) (w : iVec ℝ I) (J : Band) {X Y : Case I} {R : ℕ}
      (U : GL I (★ℤ_[2])) (r : Relabel (J.line I) (J.line I)),
      r.Mirrors (J.pMap U⁻¹.val) →
      (∀ j, Grid.In P j → m.Sound (I := Unit) (cellAt W j) (m.node j)) →
      ☆(Fits P F) → ☆(Fits P G) → (∀ j, |asVec ℝ I w j| ≤ P) →
      CentralDisplay k Y F G w → Y.Costs k R → Valid k J → X.Good k →
      X.NearCases k β (c + 3) Y →
      m.toRegisterModel.Rep (r.play ((ProbeState.probeAt W P k β F G w).band J))
        (untwist (dyGL U) ((Active.measure m hβ).run J X)) := by
  eventually M =>
  intro _ _ I _ _ _ a k β c m hβ W F G w J X Y R U r hr sound hF hG hw hY hc hJ hXg near
  have hrep := ‡(rep_probe_central P) I m hβ W F G w J sound hF hG hw hY hc
  rw [untwist_one] at hrep
  rw [(Active.measure m hβ).stable hJ hXg ⟨R, hc⟩ near, untwist_push (dy_both U), ← map_inv,
    show (dyGL U⁻¹).val = U⁻¹.val.map dyMap from rfl, (numer_dy _).push]
  exact hrep.play hr

end SectionConjecture.LogBound.JointPlan.ProbeProducts
