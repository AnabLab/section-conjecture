import SectionConjecture.LogBound.SeedEstimates.IssuedVisits
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ProfileBounds

/-!
# The starting point in the finite chart family

Trcal 114–189 and 207–258. Use the same affine coordinate and open
line as in the first horizontal edge. The compact neighbourhoods are
those chosen in the simultaneous estimate on the original grid.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds HodgeBounds Transport SurfaceMetric

variable {B : Type} {ι : B → Type} [∀ b, DecidableEq (ι b)] [∀ b, Fintype (ι b)]
    {Tag : B → Type} {T : (Σ b, Tag b) → Type} [∀ j, TopologicalSpace (T j)]
    {P : ∀ j, MarkedLines (T j)} {β : ∀ j, MarkedBlock (P j) (ι j.1)}
    (E : ∀ j, ArchChart (β j)) (V : ∀ j, Set (T j))
    (b : B) (v : Smooth (ι b))

/-- The selected grade at the base of the tour in one of the charts
of the retained family. The membership, coordinate and equalities of
the pair and flag require no clearance estimate. -/
def ChartStart (U : TopologicalSpace.Opens ℂ) (z : ℂ) : Prop :=
  ∃ l : Tag b, let j : Σ b, Tag b := ⟨b, l⟩
    ∃ x, (P j).base x ∈ V j ∧ (P j).U ((P j).base x) = U ∧
      (P j).z x = z ∧ v.B = (E j).B x ∧ v.F = (E j).F x

variable {E V b v}

/-- The affine estimate of the first edge gives the missing ball and
size estimates for the defect grid. -/
theorem ChartStart.located {U : TopologicalSpace.Opens ℂ} {z z' : ℂ} {D H k : ℝ}
    (h : ChartStart E V b v U z) (first : Edges U z z' D k)
    (hk : 0 ≤ k) (large : D ≤ H) : Located E V H k b v := by
  obtain ⟨l, x, mem, eqU, eqz, hb, hf⟩ := h
  refine ⟨l, x, mem, MarkedLines.Admits.mono ?_ hk large, hb, hf⟩
  constructor
  · rw [eqz]
    exact first.left
  · rw [eqz, eqU]
    exact first.ball_left

end SectionConjecture.LogBound.SeedEstimates.ArchSlice
