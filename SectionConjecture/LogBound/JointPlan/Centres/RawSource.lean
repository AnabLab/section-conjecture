import SectionConjecture.LogBound.JointPlan.Centres.RetainedLift

/-!
# The raw blocks of a lift are determined by its matrices

Doubt 3 of #3672, route (A1) (part of #2721). The moving tapes of the central display are
nominated from one ordinary source, the lift table, chosen before any centre is picked.
`RawBlocks M` records the two direct sums `uncut Z₀ M.first.tape = plus moving scalar` and
`uncut Z₀ M.second.tape = plus moving scalar`. A direct sum of flags determines both summands
(every step contains `0`). So a table entry `z` carries a unique `RawBlocks z.common` and a unique
`RawBlocks z.arc`, and every later `LiftMatrices.Nomination` of `z` uses exactly those tapes.
Hence statements about the source can be made on bare table entries, before `pick`
(`SelectedCentres`), and transported to `selectedBlocks` afterwards.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.JointPlan.Centres

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows
open MarkedSystems.FormalFlags

/-- A direct sum of flags determines both summands. -/
theorem plus_inj {m n : Type} {M M' : ModuleFlag ℂ m} {A A' : ModuleFlag ℂ n}
    (h : M.plus A = M'.plus A') : M = M' ∧ A = A' := by
  have key : ∀ {M M' : ModuleFlag ℂ m} {A A' : ModuleFlag ℂ n}, M.plus A = M'.plus A' →
      ∀ r, M r ≤ M' r ∧ A r ≤ A' r := by
    intro M M' A A' h r
    refine ⟨fun v hv => ?_, fun v hv => ?_⟩
    · have hs : Sum.elim v (0 : n → ℂ) ∈ M.plus A r := ModuleFlag.mem_plus.mpr ⟨hv, (A r).zero_mem⟩
      rw [h] at hs
      exact (ModuleFlag.mem_plus.mp hs).1
    · have hs : Sum.elim (0 : m → ℂ) v ∈ M.plus A r := ModuleFlag.mem_plus.mpr ⟨(M r).zero_mem, hv⟩
      rw [h] at hs
      exact (ModuleFlag.mem_plus.mp hs).2
  exact ⟨funext fun r => le_antisymm (key h r).1 (key h.symm r).1,
    funext fun r => le_antisymm (key h r).2 (key h.symm r).2⟩

namespace WireSide

variable {W I X O : FI} {h d R : ℕ} {M : Matrices W I X O h d R}

/-- The raw blocks of a lift are determined by its matrices: no choice is made when a
nomination records them. -/
instance : Subsingleton (RawBlocks M) where
  allEq q q' := by
    obtain ⟨am, sa, dm, sd, ha, hd⟩ := q
    obtain ⟨am', sa', dm', sd', ha', hd'⟩ := q'
    obtain ⟨rfl, rfl⟩ := plus_inj (ha.symm.trans ha')
    obtain ⟨rfl, rfl⟩ := plus_inj (hd.symm.trans hd')
    rfl

/-- In particular the blocks read by `LongBlocks.ofRaw` do not depend on the nomination. -/
theorem RawBlocks.eq (q q' : RawBlocks M) : q = q' := Subsingleton.elim q q'

end WireSide

end

end SectionConjecture.LogBound.JointPlan.Centres
