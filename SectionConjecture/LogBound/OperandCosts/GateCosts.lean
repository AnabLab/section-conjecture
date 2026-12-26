import SectionConjecture.LogBound.OperandCosts.Internal

/-!
# Growth budgets of the placed operand gates

Charge the moving gates, seed gates and last actions to their own budgets
before merging, as in `trchoice.tex` 34–107 and 165–207 and Addendum
Proposition 44. The internal H row of `trmean.tex` 190–222 uses the same
motions without the two last actions.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.OperandCosts

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds VolumeComparison Puiseux
open Schanuel Schanuel.Presentation Schanuel.Pairing Schanuel.ThermalPrice
open PlacementMean FullRows OperandLetters InternalSheets
open PriceRows MarkedCatalogue CostedLists SignedSamples
open OperandSheets
open scoped Classical

attribute [local instance] Banks.finite Banks.field Banks.number Banks.ports

variable {D : Design} {h o : ℕ} {k M : ℝ} {b j : ℕ} {E : Envelope} {hk : 2 ≤ k}

/-- The placed last actions carry the enlarged budget once the coefficients
of each action and its inverse satisfy the profile bounds (`trchoice.tex` 73–107). -/
theorem last_carries_of_profileBounds (A : Banks D h o) (last : GrowthBudget A.K A.e)
    (profiles : ∀ i dir, last.ProfileBounds ((A.row i).last dir)) :
    ∀ i dir, last.swell.Carries ((A.row i).last dir) :=
  fun i dir => (profiles i dir).swell

/-- Embedding stored scalar operations in the last action, with identity on the
other registers and the actual preparation permutation, costs the same budget
(`trmean.tex` 22–31 and 190–222). -/
theorem last_carries_of_stored_operations (A : Banks D h o) (last : GrowthBudget A.K A.e)
    (i : Fin h) (dir : Bool) {H R : Type}
    [Fintype H] [DecidableEq H] [Fintype R] [DecidableEq R]
    (ports : H × R ≃ (A.B i).Leg) {DJ : Air A.L qbar R}
    (p : Equiv.Perm (A.B i).Leg) (stored : Stored A.ι last DJ)
    (gate : (A.row i).last dir = downU A.ι (lastGate ports DJ p)) :
    last.Carries ((A.row i).last dir) := by
  rw [gate]
  exact (stored_lastGate A.ι stored ports p).carries

/-- A placed motion may be a moving gate, a seed gate, or a leaf carrying the
merged moving and seed charges (`trchoice.tex` 34–107, Addendum Proposition 44). -/
theorem motion_carries_merge (A : Banks D h o) (point seed : GrowthBudget A.K A.e)
    (motion : ∀ i l, point.Carries ((A.row i).placement.motion l) ∨
      seed.Carries ((A.row i).placement.motion l) ∨
      (point.merge seed).Carries ((A.row i).placement.motion l)) :
    ∀ i l, (point.merge seed).Carries ((A.row i).placement.motion l) := by
  intro i l
  rcases motion i l with hp | hs | hps
  · exact hp.up (GrowthBudget.left_le_merge point seed)
  · exact hs.up (GrowthBudget.right_le_merge point seed)
  · exact hps

/-- The same merged budget carries the motions and both last actions on all
windows (`trchoice.tex` 34–107 and 165–207, Addendum Proposition 44). -/
theorem window_paid_merge (A : Banks D h o) (point seed last : GrowthBudget A.K A.e)
    (motion : ∀ i l, point.Carries ((A.row i).placement.motion l) ∨
      seed.Carries ((A.row i).placement.motion l) ∨
      (point.merge seed).Carries ((A.row i).placement.motion l))
    (terminal : ∀ i dir, last.Carries ((A.row i).last dir)) :
    ∀ i, (A.row i).Paid (point.merge (seed.merge last)) := by
  intro i
  refine ⟨fun l => ?_, fun dir => ?_⟩
  · exact (motion_carries_merge A point seed motion i l).up
      (GrowthBudget.merge_mono le_rfl (GrowthBudget.left_le_merge seed last))
  · exact (terminal i dir).up ((GrowthBudget.right_le_merge seed last).trans
      (GrowthBudget.right_le_merge point (seed.merge last)))

/-- Install the separate gate charges on the original bank after checking the
pit inequality at its chosen depths (`trchoice.tex` 165–207, Addendum Proposition 44). -/
theorem fits_of_merged (A : Banks D h o) (point seed last : GrowthBudget A.K A.e)
    (budget : A.s = point.merge (seed.merge last))
    (motion : ∀ i l, point.Carries ((A.row i).placement.motion l) ∨
      seed.Carries ((A.row i).placement.motion l) ∨
      (point.merge seed).Carries ((A.row i).placement.motion l))
    (terminal : ∀ i dir, last.Carries ((A.row i).last dir))
    (pos : 0 < h) (depth : ∀ l, 0 < A.S l)
    (pit : tick b * (5 * (point.merge (seed.merge last)).pit A.S) ≤ signal k j * E.F)
    (letters : (D.pair.letters : ℝ) + 2 ≤ E.F) (margin : D.pair.scoreBound + M ≤ E.F)
    (heat : ∀ i, (A.B i).Heated (units hk b j) E.F)
    (size : ∃ d : ℝ, 8 * d + 2 ≤ E.F ∧ ∀ i, BankSize k b j d (A.X i)) :
    A.Fits hk b j M E where
  pos := pos
  depth := depth
  pit := by
    rw [budget]
    exact pit
  letters := letters
  margin := margin
  heat := heat
  size := size
  paid := by
    rw [budget]
    exact window_paid_merge A point seed last motion terminal

/-- The internal H row keeps the motions with the merged moving and seed
charges and uses its own pit inequality (`trmean.tex` 190–222). -/
theorem inside_paid_of_merged {A : Banks D h o} (I : Inside A)
    (point seed : GrowthBudget A.K A.e) (budget : I.s = point.merge seed)
    (motion : ∀ i l, point.Carries ((A.row i).placement.motion l) ∨
      seed.Carries ((A.row i).placement.motion l) ∨
      (point.merge seed).Carries ((A.row i).placement.motion l))
    (depth : ∀ l, 0 < I.S l)
    (pit : tick b * (5 * (point.merge seed).pit I.S) ≤ signal k j * E.F) :
    I.Paid hk b j E where
  depth := depth
  pit := by
    rw [budget]
    exact pit
  motion := by
    rw [budget]
    exact motion_carries_merge A point seed motion

end
end SectionConjecture.LogBound.OperandCosts
