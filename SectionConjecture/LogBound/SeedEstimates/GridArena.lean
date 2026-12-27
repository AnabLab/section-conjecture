import SectionConjecture.LogBound.SeedEstimates.IssuedGrid
import SectionConjecture.LogBound.SeedEstimates.IssuedReset
import SectionConjecture.LogBound.SeedEstimates.SpinSheet
import SectionConjecture.LogBound.JointPlan.Centres.CentreTarget

/-!
# A measured grid in the arena of the issued page

Transport the raw antidiagonal and the marked sheet together. The
second sheet is named by its entire ordinary representative so that
the reset identity applies directly to it.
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

/-- Remember the engine as well as the full marked representative. -/
def NamesSheet [M : World] (i : ★ℕ) {a : ★Arena} (s : Sheet a) : Prop :=
  ☆((⟨a, s⟩ : Σ a : Arena, LocalScale a) = ⟨(Q.engine i).arena, Y i⟩)

theorem measured_arena :
    let O := fun i => (Q.engine i).arena
    let marks := fun i (j : ℤ) => W i (j, -j)
    ∀ᵂ M, ∀ [BandRules M] (i : ★ℕ) {k β : ★ℝ} {c P : ℕ}
      (m : GridSystem k (Q.arenaAt i) c),
      m.W = Q.sheetAt W i → m.Generic β →
      (∀ j, Grid.In P j → m.Sound (I := Unit) (cellAt (Q.sheetAt Y i) j) (m.node j)) →
      ∃ (m' : GridSystem k ☆(O i) c) (s : Sheet ☆(O i)),
        OnSheet (A := O) marks i m'.W ∧ m'.Generic β ∧ NamesSheet Q Y i s ∧
        ∀ j, Grid.In P j → m'.Sound (I := Unit) (cellAt s j) (m'.node j) := by
  intro O marks
  eventually M =>
  intro _ i k β c P m raw generic sound
  obtain ⟨m', s, hr, gen, hs, hc⟩ :
      ∃ (m' : GridSystem k ☆(O i) c) (s : Sheet ☆(O i)),
        NamesSheet Q W i m'.W ∧ m'.Generic β ∧ NamesSheet Q Y i s ∧
        ∀ j, Grid.In P j → m'.Sound (I := Unit) (cellAt s j) (m'.node j) := by
    have e : ☆(O i) = Q.arenaAt i := ‡(arena_star Q) i
    rw [e]
    refine ⟨m, Q.sheetAt Y i, ?_, generic, ?_, sound⟩
    · rw [raw]
      unfold NamesSheet GridInputs.Input.sheetAt
      transfer +merge
      rfl
    · unfold NamesSheet GridInputs.Input.sheetAt
      transfer +merge
      rfl
  refine ⟨m', s, ?_, gen, hs, hc⟩
  unfold NamesSheet at hr
  unfold OnSheet marks O
  transfer +merge [hr]
  have eq := eq_of_heq (Sigma.mk.inj hr).2
  rw [eq]

end SectionConjecture.LogBound.SeedEstimates.M5
