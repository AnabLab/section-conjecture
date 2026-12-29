import SectionConjecture.LogBound.SeedEstimates.Defect
import SectionConjecture.LogBound.SeedGrid.Phase
import OAI.AlgebraicGeometry.ZilberPink.Transport.HodgeSums
import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.NormalizedBounds
import OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.Relabeling

/-!
# Actual Hodge states on a moving grid

Use the assigned polarized frame of the flag at each index.
Only its integer weight range is fixed. The frame, the Hodge
flag and the binary marking may all change with the phase.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds LimitStates Schanuel.MovingFlags Transport Filter HodgeBounds
open scoped Grid Alphabet

local instance : FullBandLaws := FullBandLaws.holds
local instance : FullBand.Core := FullBand.Core.holds

attribute [local instance] Vec.Variations.holds

namespace HodgeState

variable {α : Type} {A : Batch α} {t : Therm}
    {W : ℤ → ComplexBandFamily A t Unit} {L : ℕ}

/-- One finite intersection over weights suffices even if the
weight on a particular line changes from one index to the next. -/
theorem simultaneous (good : ∀ j : ℤ, |j| ≤ L → (W j).Good) :
    ∀ᶠ i in A.U, ∀ j : ℤ, |j| ≤ L → (W j i).Localized ∧ (W j i).Maxwell := by
  have h (j : ↥(Finset.Icc (-(L : ℤ)) L)) :=
    good j.val (abs_le.mpr (Finset.mem_Icc.mp j.property))
  filter_upwards [eventually_all.mpr fun j => (h j).localized.and (h j).maxwell] with i hi j hj
  exact hi ⟨j, Finset.mem_Icc.mpr (abs_le.mp hj)⟩

theorem select (good : ∀ j : ℤ, |j| ≤ L → (W j).Good)
    {q : α → ℤ} (bound : ∀ᶠ i in A.U, |q i| ≤ L) :
    BandFamily.Good (B := A) (t := t) (I := Unit) (fun i => W (q i) i) := by
  have h := ((simultaneous good).and bound).mono fun i hi => hi.1 (q i) hi.2
  exact ⟨h.mono fun _ v => v.1, h.mono fun _ v => v.2⟩

variable {I : Type} [DecidableEq I] [Fintype I]

/-- Use the very frame witnessing the definition of the raw
assignment. This also identifies it away from the set where
the grid has the two asymptotic properties. -/
theorem chosen {a : Arena} (w : ℤ → ComplexState a t Unit) {x : Smooth I}
    (hx : x.Regular) :
    ∃ q g, IteratedPeriods.PolarizedFlagFrame x.B x.F q g ∧
      Smooth.roll (a := a) (t := t) x w = (StateSpace.cfamily (w ∘ q)).wire g := by
  obtain ⟨q,g,h⟩ := Vec.Variations.frame hx.positive
  exact Classical.epsilon_spec
    (p := fun y => ∃ p M, IteratedPeriods.PolarizedFlagFrame x.B x.F p M ∧
      y = (StateSpace.cfamily (w ∘ p)).wire M) ⟨_,q,g,h,rfl⟩

variable [A.VanishingBatch]

theorem roll (good : ∀ j : ℤ, |j| ≤ L → (W j).Good)
    {x : α → Smooth I} (hx : ∀ i, (x i).Regular)
    (bounds : ∀ᶠ i in A.U, (x i).B.L ≤ L) :
    BandFamily.Good (B := A) (t := t) (I := I) (fun i => Smooth.roll (a := A.arena i) (t := t) (x i) (fun j => W j i)) := by
  choose q g hf he using fun i => chosen (fun j => W j i) (hx i)
  have hw (s : I) : BandFamily.Good (B := A) (t := t) (I := Unit)
      (fun i => W (q i s) i) := by
    apply select good
    exact bounds.mono fun i hi => (abs_le.mpr ((hf i).step_bounds s)).trans (by exact_mod_cast hi)
  rw [funext he]
  exact (BandFamily.Good.cfamily hw).wire (g := g) (.of_forall fun i => (hf i).isUnit)

end HodgeState
end
end SectionConjecture.LogBound.SeedEstimates
