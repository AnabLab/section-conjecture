import SectionConjecture.LogBound.SeedEstimates.RequestHome
import SectionConjecture.LogBound.SeedEstimates.RequestReading
import SectionConjecture.LogBound.SeedEstimates.LandingReturn
import SectionConjecture.LogBound.SeedEstimates.DetectorGrade

/-!
# The ordered product on the diagonal returns

Use the actual landing of the pass chain in each requested pair.
All the diagonal readings occur at the same two angles. A single
integral change of marking recovers the original sample at every
angle of the circle.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Transport Period Matrix VariationTuple HodgeBounds HodgeBounds.FourierGates HodgeBounds.DiagramBounds
open ArchSlice.Wire.Letters
open scoped LaurentSeries Classical

open RootedSweep

universe z v

variable {K : IntermediateField ℚ ℂ} {P : Desk K → Prop} {d E : Subtype P}
    [Tangent.Current] {N : Generators d} {B : Tests N}

namespace PairRequest

variable (q : PairRequest B E) (ℓ : PrescribedBranch ℂ) (p : EmbeddingReturn E.1)

abbrev gradeAt := M5.grade q.w q.f q.axis q.slope ℓ (q.chain.back p)

local notation "g" => q.gradeAt ℓ p

/-- The two target arcs used for the comparison with the generating line. -/
def targetArcs : q.Arcs :=
  ⟨q.Y.b.arc (g).p.y ((g).p.φ ∘ (g).left), q.Y.b.arc (g).p.y ((g).p.φ ∘ (g).right)⟩

/-- A return with the same evaluated slopes and the target on both sides. -/
def targetGrade : Displaced.Grade q.n :=
  ⟨q.Y, ⟨(g).p.y, (g).p.y, RingHom.id _, rfl⟩, (g).p.φ ∘ (g).left,
    (g).p.φ ∘ (g).right, (g).phase, (g).turn⟩

/-- The target grade can be obtained by replacing the return on the
final desk. In particular the different passes do not require
separate choices of displacement. -/
theorem gradeAt_landing : q.gradeAt ℓ (atLanding p) = q.targetGrade ℓ p := by
  have left : (g).p.φ ∘ (g).left =
      Pi.single q.axis (q.D.1.eval (q.chain.back p).y q.slope) :=
    M5.grade_left q.w q.f q.axis q.slope ℓ (q.chain.back p)
  have right : (g).p.φ ∘ (g).right = 0 :=
    M5.grade_right q.w q.f q.axis q.slope ℓ (q.chain.back p)
  unfold targetGrade
  erw [left, right]
  unfold gradeAt
  rw [RefinementChain.back_landing]
  rfl

/-- The two local hypotheses for applying the detector comparison.
The second is the change of home in #4105. -/
def FitsAt : Prop :=
  (∃ n, (g).Fits n (ℓ.S true) (M5.rootAngle ℓ)) ∧
  ∀ {s₀ : ℂ} {α₀ : ℝ}, ((g).mark s₀ α₀).Regular →
    ((q.targetGrade ℓ p).mark s₀ α₀).Regular →
    ∃ d : GL q.frame.α ℤ_[2], ∀ (s : ℂ) (α : ℝ), ((q.targetGrade ℓ p).mark s α).Regular →
      (g).mark s α = placed d ((q.targetGrade ℓ p).mark s α)

def targetAt (z : Spin) : Smooth q.frame.α :=
  (q.targetGrade ℓ p).mark (swirl (ℓ.S true) z) (M5.rootAngle ℓ z)

set_option maxHeartbeats 400000 in
theorem home (h : q.FitsAt ℓ p) :
    (q.presentation (q.targetArcs ℓ p)).Home ℓ
      (fun z => q.sampleAt ℓ p (swirl (ℓ.S true) z) (M5.rootAngle ℓ z)) (q.targetAt ℓ p) := by
  obtain ⟨⟨n, fits⟩, change⟩ := h
  obtain ⟨d, same, _, hits⟩ := M5.grade_hits q.w q.f q.axis q.slope ℓ (q.chain.back p)
    q.selected.readiness.2 fits change
  refine ⟨⟨d, same⟩, fun z => ?_⟩
  obtain ⟨s, τ, ⟨hs, ht⟩, hit⟩ := hits (z true) (z false)
  have e : pair (z true) (z false) = z := by funext j; cases j <;> rfl
  rw [hs, ht, e] at hit
  exact hit

/-- Starting at the landing itself removes the comparison of two
arithmetic transports. Only the lift and radius hypotheses remain. -/
theorem diagonal (h : ∃ n, (g).Fits n (ℓ.S true) (M5.rootAngle ℓ)) :
    (q.presentation (q.targetArcs ℓ p)).Home ℓ (q.targetAt ℓ p) (q.targetAt ℓ p) := by
  obtain ⟨n, fits⟩ := h
  have same : (q.targetGrade ℓ p).Fits n (ℓ.S true) (M5.rootAngle ℓ) := fits
  apply GradePresentation.Home.of_hits
  intro z
  obtain ⟨τ, ⟨_, ht⟩, hit⟩ := same.presentation q.selected.readiness.2
    (fun _ => M5.phase_turn ℓ) (z true) (z false)
  have e : pair (z true) (z false) = z := by funext j; cases j <;> rfl
  rw [ht, e] at hit
  exact hit

end PairRequest

namespace Requests

variable {i : Input E.1.A (EmbeddingReturn E.1)} {q : Requests.{z,v} B E i} {a : q.Emission}

def arcsAt (q : Requests.{z,v} B E i) (ℓ : PrescribedBranch ℂ) (p : EmbeddingReturn E.1) : q.Arcs :=
  fun j => (q.ask j).targetArcs ℓ p

def Emission.direct (a : q.Emission) (ℓ : PrescribedBranch ℂ) (p : EmbeddingReturn E.1)
    (z : Spin) : Smooth i.n.α := a.atReturn ℓ p (swirl (ℓ.S true) z) (M5.rootAngle ℓ z)

def Emission.diag (a : q.Emission) (ℓ : PrescribedBranch ℂ) (p : EmbeddingReturn E.1)
    (z : Spin) : Smooth i.n.α := a.play fun j => (q.ask j).targetAt ℓ p z

/-- This is the very table used for the selected note, evaluated on
the diagonal return at the displaced point. -/
theorem Emission.diag_eq (a : q.Emission) (ℓ : PrescribedBranch ℂ) (p : EmbeddingReturn E.1) :
    a.diag ℓ p = a.direct ℓ (atLanding p) := by
  funext z
  apply congrArg a.play
  funext j
  change ((q.ask j).targetGrade ℓ p).mark _ _ =
    ((q.ask j).gradeAt ℓ (atLanding p)).mark _ _
  rw [PairRequest.gradeAt_landing]

theorem Assembly.at_target (u : Assembly q a) (ℓ : PrescribedBranch ℂ) (p : EmbeddingReturn E.1)
    (h : ∀ j, (q.ask j).FitsAt ℓ p) :
    (u.atArcs (q.arcsAt ℓ p)).Home ℓ (a.direct ℓ p) (a.diag ℓ p) :=
  u.home _ (fun z => q.samplesAt ℓ p (swirl (ℓ.S true) z) (M5.rootAngle ℓ z))
    (fun z j => (q.ask j).targetAt ℓ p z) (fun j => (q.ask j).home ℓ p (h j))

theorem Assembly.on_diagonal (u : Assembly q a) (ℓ : PrescribedBranch ℂ) (p : EmbeddingReturn E.1)
    (h : ∀ j, ∃ n, ((q.ask j).gradeAt ℓ p).Fits n (ℓ.S true) (M5.rootAngle ℓ)) :
    (u.atArcs (q.arcsAt ℓ p)).Home ℓ (a.direct ℓ (atLanding p)) (a.direct ℓ (atLanding p)) := by
  rw [← Emission.diag_eq]
  exact u.home _ (fun z j => (q.ask j).targetAt ℓ p z)
    (fun z j => (q.ask j).targetAt ℓ p z) (fun j => (q.ask j).diagonal ℓ p (h j))

end Requests
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
