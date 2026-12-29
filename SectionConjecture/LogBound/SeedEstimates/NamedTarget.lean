import SectionConjecture.LogBound.SeedEstimates.GridArena

/-!
# The original target on the marked grid

The arena in the calibration is obtained by transferring the family of
ordinary arenas. On the measured grid the arena comes from the
transferred engine instead. Keep the prescribed relabel as they agree.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.M5

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds Schanuel Filter Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter DigitWindows LimitStates
open CircleSeed MarkedWires Grid Groups JointPlan.DiskCentre
open Nonstandard Wire Wire.Register HodgeState ArchSlice Transport.PeriodCalibration Active
open Active.Stage
open scoped Grid Alphabet

open Availability Matrix PadCalculus ValuedLattice ScalarCopy.Labels
open JointPlan.ProbeProducts JointPlan.Centres
open OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation hiding ht Maps
open MarkedSystems FormalFlags
open OrdinaryTree LeafSeat

variable {V : Flags.Survey} {sch : V.Schedule} (Q : GridInputs.Input sch)
    (W Y : ∀ i, LocalScale (Q.engine i).arena)


variable (n : FI)
local notation "J" => Ix.E (columns n)

/-- Transfer the marked point without any further relabel of the register. -/
theorem named_target (b : CentralBand) (len : ℕ → ℕ) (P : ℕ)
    (Pt : ∀ i, (Q.engine i).arena (Band.regionWire (b.band (len i)) n).X) :
    let O := fun i => (Q.engine i).arena
    ∀ᵂ M, ∀ [IndexWorld M] [BandRules M] [Fintype J] (i : ★ℕ)
      (s : Sheet ☆(O i)), NamesSheet Q Y i s →
      let b₀ : ★CentralBand := ☆b
      let l := ☆(len i)
      let B : Band := ☆(b₀.band l)
      ∀ (k β : ★ℝ) (F G : iFlt ℂ J) (ω : iVec ℝ J)
        (a : Relabel (B.line J) (B.line J)),
      (☆(Pt i) : (CircleSeed.after (☆b) ☆(len i) (☆n)).Register (Q.arenaAt i)) =
        (a.play ((JointPlan.ProbeState.probeAt (Q.sheetAt Y i) P k β F G ω).band B)).shift
          (diskCap.lo - rig.lo) →
      (☆(Pt i) : (CircleSeed.after (☆b) ☆(len i) (☆n)).Register ☆(O i)) =
        (a.play ((JointPlan.ProbeState.probeAt s P k β F G ω).band B)).shift
          (diskCap.lo - rig.lo) := by
  intro O
  eventually M =>
  intro _ _ _ i s name b₀ l B k β F G ω a tgt
  let out := CircleSeed.after (☆b) ☆(len i) (☆n)
  let names (o : ★Arena) (y : out.Register o) :=
    ☆((⟨o, out, y⟩ : Σ a : Arena, Σ J₀ : PairedData, a J₀.X) =
       ⟨(Q.engine i).arena, Band.regionWire (b.band (len i)) n, Pt i⟩)
  have result : ∀ s : Sheet ☆(O i), NamesSheet Q Y i s →
      ∃ y : out.Register ☆(O i), names _ y ∧
        y = (a.play ((JointPlan.ProbeState.probeAt s P k β F G ω).band B)).shift
          (diskCap.lo - rig.lo) := by
    have e : ☆(O i) = Q.arenaAt i := ‡(arena_star Q) i
    rw [e]
    intro s' h
    have same : s' = Q.sheetAt Y i := by
      unfold NamesSheet at h
      unfold GridInputs.Input.sheetAt
      transfer +merge [h]
      exact eq_of_heq (Sigma.mk.inj h).2
    rw [same]
    refine ⟨_, ?_, tgt⟩
    unfold names out CircleSeed.after Band.wire
    transfer +merge
    rfl
  obtain ⟨y, hy, eq⟩ := result s name
  rw [← eq]
  unfold names out CircleSeed.after Band.wire O at *
  transfer +merge [hy]
  have h := eq_of_heq (Sigma.mk.inj hy).2
  exact (eq_of_heq (Sigma.mk.inj h).2).symm

end SectionConjecture.LogBound.SeedEstimates.M5
