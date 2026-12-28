import SectionConjecture.LogBound.JointPlan.Centres.MatchedColumns
import SectionConjecture.LogBound.JointPlan.Centres.ArcFrames
import SectionConjecture.LogBound.JointPlan.Centres.SplitScalarBounds

/-!
# Bounded matched frames for the split displays

Use the same moving extraction and scalar centring on the two factors.
On the first factor the resulting basis is for the split tape, before
undoing the output shear. On the second factor it is already the basis
of the required dormant tape.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.WireSide

open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows
open OAI.AlgebraicGeometry.ZilberPink Nonstandard Grid ValuedLattice
open FlagInterpolation MarkedWires Restriction MeasuredFlags Equations.Jet Matrix
open scoped Alphabet

variable {W I X O : FI} {h d R : ℕ} {band : CentralBand} {a : WireSide W h d R band}

local notation "Z" => systems W h d R I X O
local notation "L" => ListIndex (Systems.shape Z)

variable {H : Ranks.Hodge h d R} {A : HodgeData (systems W h d R I X O).shape H}
    {arc : Bool} {p : Location A arc} {E : Extension p}
    {Q : BlockBases (systems W h d R I X O)} {B : ℝ}

def duplicatePrice (a : WireSide W h d R band) (B : ℝ) : ℝ :=
  max 1 (entrySum (a.basis.project.map (Int.cast : ℤ → ℂ)) *
    ((Fintype.card W.α * (Fintype.card W.α * B)) * Fintype.card W.α *
      (Fintype.card W.α * (Fintype.card W.α * B))))

theorem MovingAdapted.insertCopy_le {M : BlockFrame W.α}
    (ha : a.MovingAdapted M) (hB : 0 ≤ B) (hb : M.Bounded B)
    (l : LongScalar Z) (j : W.α) : ‖ha.insertCopy I X O l j‖ ≤ duplicatePrice a B := by
  have h0 : 0 ≤ duplicatePrice a B := zero_le_one.trans (le_max_left _ _)
  rcases l with ((l | l) | ⟨⟩ | l | l | l)
  · exact (ha.copyMatrix_entry_le hB hb l j).trans (le_max_right _ _)
  all_goals
    change ‖(0 : ℂ)‖ ≤ duplicatePrice a B
    rwa [norm_zero]

namespace BlockBases.Readings

set_option maxHeartbeats 400000 in
private theorem matched (q : Q.Readings a E) (w : ℕ) (N : BlockFrame W.α)
    (hB : 0 ≤ B) (hs : (splitScalarFrame E).Bounded B) (hm : a.MovingSimultaneous N B)
    (step : ∀ (M : BlockFrame W.α) (ha : a.MovingAdapted M), M.tape = N.tape →
      ∀ k u, u ∈ M.tape k → E.copyStep k (ha.copyMatrix *ᵥ u)) :
    Simultaneous (a.presentation I X O w) arc (blockMatrix Z N Q.dormantScalar).tape
      (Fintype.card L * (duplicatePrice a B * B)) := by
  obtain ⟨M, hM, ha, hb⟩ := hm
  let V := duplicateFrame Z M (splitScalarFrame E) (ha.insertCopy I X O)
  have ht : V.tape = (blockMatrix Z N Q.dormantScalar).tape := by
    have hD : ∀ k u, u ∈ M.tape k → ha.insertCopy I X O *ᵥ u ∈ (splitScalarFrame E).tape k := by
      intro k u hu
      rw [ha.insertCopy_apply, splitScalarFrame_mem]
      exact ⟨step M ha hM k u hu, fun _ => ⟨rfl, rfl, rfl, rfl⟩, outputStep_zero A E k⟩
    unfold V
    rw [duplicateFrame_tape Z M (splitScalarFrame E) (ha.insertCopy I X O) hD]
    exact blockMatrix_tape_eq Z hM q.splitScalar_tape
  have hc : V.cost ≤ Fintype.card L * (duplicatePrice a B * B) :=
    duplicateFrame_cost Z M (splitScalarFrame E) (ha.insertCopy I X O)
      (C := duplicatePrice a B) hB (le_max_left _ _) hb hs
      (ha.insertCopy_le (I := I) (X := X) (O := O) hB hb)
  have showV : V.Exhibits (a.presentation I X O w) arc :=
    ⟨ha.matched_kernel E w, fun _ => ha.matched_preliminary E w⟩
  rw [← ht]
  exact showV.simultaneous hc

theorem matched_first (q : Q.Readings a E) (w : ℕ)
    (hB : 0 ≤ B) (hs : (splitScalarFrame E).Bounded B) (hm : a.MovingSimultaneous Q.moving B) :
    Simultaneous (a.presentation I X O w) arc (blockMatrix Z Q.moving Q.dormantScalar).tape
      (Fintype.card L * (duplicatePrice a B * B)) :=
  q.matched w _ hB hs hm fun _ ha hM => ha.copyMatrix_active q hM

theorem matched_second (q : Q.Readings a E) (w : ℕ)
    (hB : 0 ≤ B) (hs : (splitScalarFrame E).Bounded B)
    (hm : a.MovingSimultaneous Q.dormantMoving B) :
    Simultaneous (a.presentation I X O w) arc Q.second.tape
      (Fintype.card L * (duplicatePrice a B * B)) :=
  q.matched w _ hB hs hm fun _ ha hM => ha.copyMatrix_dormant q hM

end BlockBases.Readings

end SectionConjecture.LogBound.JointPlan.Centres.WireSide
