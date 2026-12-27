import SectionConjecture.LogBound.SeedEstimates.RequestTarget
import SectionConjecture.LogBound.SeedEstimates.EnlargedRegion

/-!
# Diagonal readings on the enlarged estimate

The return on the last desk can land outside the original detector
region. Enlarge that region while preserving its frame, both tangent
directions, the turns and the actual marks. A single threshold suffices
for every slot of the ordered sample.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Transport Period Matrix VariationTuple HodgeBounds HodgeBounds.FourierGates
open HodgeBounds.DiagramBounds
open ArchSlice.Wire.Letters
open scoped LaurentSeries Classical

open RootedSweep

universe z v

variable {K : IntermediateField ℚ ℂ} {P : Desk K → Prop} {d E : Subtype P}
    [Tangent.Current] {N : Generators d} {B : Tests N}

namespace PairRequest

/-- The new estimate does not enter the arc presentations or the value
of the paired note. It is used only to certify the lifts. -/
theorem diagonal_on_window (q : PairRequest B E) (W : Set E.1.Mark) (hW : IsCompact W) :
    ∃ T : ℝ, ∀ ℓ : PrescribedBranch ℂ, T < ℓ.S true → T ≤ ℓ.S false →
      ∀ p : EmbeddingReturn E.1, p.y ∈ W →
        (q.presentation (q.targetArcs ℓ p)).Home ℓ (q.targetAt ℓ p) (q.targetAt ℓ p) := by
  obtain ⟨k, m, good, _, u, _, bounds⟩ := q.compact_enlarged W hW
  let Y := q.onWindow (q.Y.S ∪ q.windowMarks W) k
  refine ⟨Y.K * u, ?_⟩
  intro ℓ hs ht p hp
  obtain ⟨ready, left, right⟩ := bounds p hp
  let g : Displaced.Grade q.n := {q.targetGrade ℓ p with X := Y}
  have fit : g.Fits (m + m + 1) (ℓ.S true) (M5.rootAngle ℓ) := by
    refine ⟨m, u, ℓ.S false, Nat.lt_succ_self _, good, ready, ?_, ?_, hs, ht,
      fun θ => M5.phase_bounds ℓ _⟩
    · change ‖(q.gradeAt ℓ p).p.φ ∘ (q.gradeAt ℓ p).left‖ ≤ Real.exp u
      unfold gradeAt
      rw [M5.grade_left]
      exact left
    · change ‖(q.gradeAt ℓ p).p.φ ∘ (q.gradeAt ℓ p).right‖ ≤ Real.exp u
      unfold gradeAt
      rw [M5.grade_right]
      exact right
  apply GradePresentation.Home.of_hits
  intro z
  obtain ⟨τ, ⟨_, ht'⟩, hit⟩ := fit.presentation q.selected.readiness.2
    (fun _ => M5.phase_turn ℓ) (z true) (z false)
  have e : pair (z true) (z false) = z := by funext j; cases j <;> rfl
  rw [ht', e] at hit
  exact hit

end PairRequest

namespace Requests

variable {i : Input E.1.A (EmbeddingReturn E.1)} {q : Requests.{z,v} B E i} {a : q.Emission}

/-- Every slot has the same landing and the same two sampling angles.
The threshold is chosen before the branch or return. -/
theorem Assembly.on_window (u : Assembly q a) (W : Set E.1.Mark) (hW : IsCompact W) :
    ∃ T : ℝ, ∀ ℓ : PrescribedBranch ℂ, T < ℓ.S true → T ≤ ℓ.S false →
      ∀ p : EmbeddingReturn E.1, p.y ∈ W →
        (u.atArcs (q.arcsAt ℓ p)).Home ℓ (a.direct ℓ (atLanding p)) (a.direct ℓ (atLanding p)) := by
  choose t ht using fun j => (q.ask j).diagonal_on_window W hW
  obtain ⟨T, hT⟩ := (Set.finite_range t).bddAbove
  refine ⟨T, ?_⟩
  intro ℓ hs hd p hp
  rw [← Emission.diag_eq]
  apply u.home _ (fun z j => (q.ask j).targetAt ℓ p z) (fun z j => (q.ask j).targetAt ℓ p z)
  intro j
  have hj : t j ≤ T := hT ⟨j, rfl⟩
  exact ht j ℓ (hj.trans_lt hs) (hj.trans hd) p hp

end Requests
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
