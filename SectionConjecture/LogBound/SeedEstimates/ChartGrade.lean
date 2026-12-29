import SectionConjecture.LogBound.SeedEstimates.IssuedVisits
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PeriodAssignment

/-!
# Locate the selected grade at the starting lift

Use the clearance of the first edge for the endpoint estimates.
The polarization of the same chart gives positivity. The bound on
its weights leaves one more grid step for horizontal edge costs.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds HodgeBounds Transport Matrix

variable {B : Type} {ι : B → Type} [∀ b, DecidableEq (ι b)] [∀ b, Fintype (ι b)]
    {Tag : B → Type} {T : (Σ b, Tag b) → Type} [∀ j, TopologicalSpace (T j)]
    {P : ∀ j, MarkedLines (T j)} {β : ∀ j, MarkedBlock (P j) (ι j.1)}
    {E : ∀ j, ArchChart (β j)} {V : ∀ j, Set (T j)}
    {H k D : ℝ} {N : ℕ} {b : B} {l : Tag b}

/-- The chart for a selected grade gives the location needed by
`OnGrid`, and regularity and the degree bound for the grid defect.
The dyadic transport belongs to the supplied grade. -/
theorem chart_grade (v : Smooth (ι b)) {t : T ⟨b, l⟩}
    (s : HyperbolicMarking (P ⟨b, l⟩) t)
    (plays : (E ⟨b, l⟩).Plays N) (mem : t ∈ V ⟨b, l⟩)
    (admit : (P ⟨b, l⟩).Admits D k s.atMark) (hk : 0 ≤ k) (large : D ≤ H)
    (hB : v.B = (E ⟨b, l⟩).B s.atMark) (hF : v.F = (E ⟨b, l⟩).F s.atMark)
    (integral : ∃ g : GL (ι b) ℤ_[2], GeneralLinearGroup.map (algebraMap ℤ_[2] ℚ_[2]) g = v.m)
    (width : ∀ x, ((E ⟨b, l⟩).B x).L < N) :
    Located E V H k b v ∧ v.Regular ∧ v.B.L < N := by
  refine ⟨⟨l, s.atMark, ?_, admit.mono hk large, hB, hF⟩, ⟨?_, integral⟩, ?_⟩
  · rwa [HyperbolicMarking.atMark, s.loft.base]
  · rw [hB, hF]
    exact plays.pos _
  · rw [hB]
    exact width _

end SectionConjecture.LogBound.SeedEstimates.ArchSlice
