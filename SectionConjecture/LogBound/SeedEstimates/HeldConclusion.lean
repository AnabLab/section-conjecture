import SectionConjecture.LogBound.JointPlan.Centres.NominatedSamples
import SectionConjecture.LogBound.SeedEstimates.MarkedLanding

/-!
# Physical sources for the two flags of a retained display

The landing prescribes the moving tapes. Realize the displaced scalar
equation by an invertible change of the split basis, and apply the
specialization of the same window. Read the two costs against the
display measured at the retained lift.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.WireSide

open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows
open MarkedWires Restriction FlagInterpolation JointPlan.ProbeProducts
open MarkedSystems.FormalFlags
open scoped Alphabet

variable {W I X O : FI} {h d R : ℕ}

local notation "Z₀" => systems W h d R I X O
local notation "L" => LongScalar (systems W h d R I X O)

/-- The inverse adds back the same output correction. No bound on the
size of the shear is needed to exhibit the ordinary basis. -/
theorem corrected_scalar_frame (C : (L → ℂ) →ₗ[ℂ] (O.α → ℂ))
    (kill : ∀ o, C (scalarPure o) = 0) (F : BlockFrame L) :
    ∃ A : BlockFrame L, A.tape = push (liftScalarMatrix C) F.tape := by
  have neg : ∀ o, (-C) (scalarPure o) = 0 := by
    intro o
    rw [LinearMap.neg_apply, kill, neg_zero]
  have unit : IsUnit (liftScalarMatrix C) := by
    refine ⟨⟨liftScalarMatrix C, liftScalarMatrix (-C), ?_, ?_⟩, rfl⟩
    · rw [liftScalarMatrix_mul C (-C) kill, add_neg_cancel, liftScalarMatrix_zero]
    · rw [liftScalarMatrix_mul (-C) C neg, neg_add_cancel, liftScalarMatrix_zero]
  refine ⟨⟨F.degree, liftScalarMatrix C * F.mat, unit.mul F.unit⟩, ?_⟩
  exact push_mul (liftScalarMatrix C) F.mat (std F.degree)

/-- Both reindexing statements of the retained display determine the
full original tapes, even if its bases were adapted after selection. -/
theorem RawBlocks.display_tapes {H : Ranks.Hodge h d R} {A : HodgeData (Z₀).shape H}
    {M : Matrices W I X O h d R} (raw : RawBlocks M) {energy : ℝ}
    {display : Display (Z₀).shape}
    (reads : (LongBlocks.ofRaw A energy raw).Reads display) :
    display.active = M.first.tape ∧ display.dormant = M.second.tape := by
  have act : uncut Z₀ display.active = ModuleFlag.plus raw.activeMoving raw.activeScalar := by
    funext k
    apply Submodule.ext
    intro v
    exact (reads.1 k v).symm
  have dorm : uncut Z₀ display.dormant = ModuleFlag.plus raw.dormantMoving raw.dormantScalar := by
    funext k
    apply Submodule.ext
    intro v
    exact (reads.2.1 k v).symm
  exact ⟨(ambientTape_of_uncut Z₀ act).symm.trans (ambientTape_of_uncut Z₀ raw.active),
    (ambientTape_of_uncut Z₀ dorm).symm.trans (ambientTape_of_uncut Z₀ raw.dormant)⟩

end SectionConjecture.LogBound.JointPlan.Centres.WireSide

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Bare.Window

open OAI.AlgebraicGeometry.ZilberPink Availability
open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows
open MarkedSystems FormalFlags FlagInterpolation MarkedWires
open JointPlan.Centres JointPlan.ProbeProducts Restriction WireSide
open FactorialColumns (torusAt)
open scoped Alphabet

variable {S V ι : Type} [CommRing S] [Tangent.Current] [Finite ι]
    {D : Bare S V ι} {plan : Plan D.φ D.root.n D.root.shot D.root.flag}
    (win : D.Window plan) {I X O : FI} {h d R : ℕ} {v : V}

set_option maxHeartbeats 400000 in
/-- Apply to either landing of the held pair. The Hodge data of the
nominated table and the data used for the scalar equation can be
given separately, as in the output of the registered layer. -/
theorem held_conclusion (hs : win.Specializes)
    {M : WireSide.Matrices D.root.n I X O h d R} (raw : RawBlocks M)
    {H₀ : Ranks.Hodge h d R} {A₀ : HodgeData (Restriction.systems D.root.n h d R I X O).shape H₀}
    {energy : ℝ}
    {display : Display (Restriction.systems D.root.n h d R I X O).shape}
    (reads : (LongBlocks.ofRaw A₀ energy raw).Reads display)
    {P Q : Tape ℂ D.root.n.α} (land : win.Lands v P Q)
    {H : Ranks.Hodge h d R} {A : HodgeData (Restriction.systems D.root.n h d R I X O).shape H}
    {side : Bool}
    {p : Location A side} {j : Fin R}
    {y : A.outputVariables.α → ℂˣ} {Y : A.outputVariables.α → ℂ}
    {u f : A.outputVariables.α} {hR : 1 < R} {anchor : Fin h} {scale : ℂ} {k x : ℝ}
    (record : ReadRecordAt (A := A) p j y Y u f hR anchor scale k x M P Q) :
    let E := torusAt p tatePeriodUnit y Y u f
    let C := displacedScalarCorrection p j tatePeriodUnit y Y u f
    let F := push (liftScalarMatrix C) (splitScalarFrame E).tape
    let G := (splitScalarFrame E).tape
    ∃ (N : WireSide.Matrices D.root.n I X O h d R) (physical : RawBlocks N),
      win.Source v N ∧ N.moving = M.moving ∧ N.allowance = M.allowance ∧
      physical.activeMoving = P ∧ physical.dormantMoving = Q ∧
      physical.activeScalar = F ∧ physical.dormantScalar = G ∧
      N.first.tape = ambientTape (Restriction.systems D.root.n h d R I X O) P F ∧
      N.second.tape = ambientTape (Restriction.systems D.root.n h d R I X O) Q G ∧
      PaidColumns (1 + 4 * (2 * R - 1)) k x display.active N.first.tape ∧
      PaidColumns (1 + 4 * (2 * R - 1)) k x display.dormant N.second.tape := by
  intro E C F G
  obtain ⟨A₁, corr⟩ := corrected_scalar_frame (W := D.root.n) (I := I) (X := X)
    (O := O) (h := h) (d := d) (R := R) C
    (displacedScalarCorrection_pure p j tatePeriodUnit y Y u f) (splitScalarFrame E)
  obtain ⟨bases, first, second, landing⟩ :=
    win.choose_landing (p := v) (I := I) (X := X) (O := O) (h := h) (t := d) (r := R)
      hs land.inside A₁ (splitScalarFrame E)
  let N := bases.matrices M.moving M.allowance
  let physical : RawBlocks N := bases.raw_matrices M.moving M.allowance
  have a : physical.activeMoving = P := landing.active.trans land.active.symm
  have b : physical.dormantMoving = Q := landing.dormant.trans land.dormant.symm
  have c : physical.activeScalar = F := (congrArg BlockFrame.tape first).trans corr
  have e : physical.dormantScalar = G := congrArg BlockFrame.tape second
  have f₁ : N.first.tape = ambientTape (Restriction.systems D.root.n h d R I X O) P F := by
    rw [← a, ← c]
    exact (ambientTape_of_uncut (Restriction.systems D.root.n h d R I X O) physical.active).symm
  have f₂ : N.second.tape = ambientTape (Restriction.systems D.root.n h d R I X O) Q G := by
    rw [← b, ← e]
    exact (ambientTape_of_uncut (Restriction.systems D.root.n h d R I X O) physical.dormant).symm
  obtain ⟨active, dormant⟩ := raw.display_tapes reads
  refine ⟨N, physical, (win.source_iff_lands hs physical).mpr landing,
    rfl, rfl, a, b, c, e, f₁, f₂, ?_, ?_⟩
  · rw [active, f₁]
    exact record.1
  · rw [dormant, f₂]
    exact record.2.1

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Bare.Window
