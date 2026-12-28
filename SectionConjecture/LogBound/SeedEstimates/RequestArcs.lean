import SectionConjecture.LogBound.SeedEstimates.RequestCoeffs
import SectionConjecture.LogBound.SeedEstimates.PlanHits

/-!
# The actual spins on the fixed tensor frame

Trmark 155–220. Evaluate the sections at one mark for all occurrences,
then take the two angular hits of the plan on these very arcs. At the
landing the same flag occurs on both sides of the comparison.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Transport Period Matrix HodgeBounds HodgeBounds.FourierGates
open RootedSweep ArchSlice.Wire.Letters
open scoped Classical

universe z v

variable {K : IntermediateField ℚ ℂ} {P : Desk K → Prop} {d E : Subtype P}
    [Tangent.Current] {N : Generators d} {B : Tests N} {n : FI}

namespace GradePresentation.Equations

variable {A : GradePresentation n} {X : PrescribedBranch ℂ → EmbeddingReturn E.1 →
    GradePresentation n} (v : Equations (E := E) A X)

def arcs (ℓ : PrescribedBranch ℂ) (p : EmbeddingReturn E.1) : ∀ j, Arc (A.O.B j) :=
  (v.eval ℓ p).choose

theorem reads (ℓ : PrescribedBranch ℂ) (p : EmbeddingReturn E.1) :
    ReadsOn A.V (v.arcs ℓ p) (X ℓ p).V ∧
    (∀ j i, E.1.eval p.y (v.base j i) = (v.arcs ℓ p j).b i) ∧
    (∀ j i, E.1.eval p.y (v.slope j i) = (v.arcs ℓ p j).slope i) :=
  (v.eval ℓ p).choose_spec

theorem good (y : E.1.Mark) :
    ∀ j, E.1.eval y ∘ v.base j ∈ (A.O.B j).face.good := by
  let ℓ : PrescribedBranch ℂ := ⟨1, 1, IsPrimitiveRoot.one, 0⟩
  obtain ⟨α, _, hb, _⟩ := v.eval ℓ ⟨y, y, RingHom.id _, rfl⟩
  intro j
  have eq : E.1.eval y ∘ v.base j = (α j).b := funext (hb j)
  rw [eq]
  exact (A.O.B j).face.good_coord (α j).base

end GradePresentation.Equations

namespace Requests

variable {s : Input E.1.A (EmbeddingReturn E.1)} {q : Requests.{z,v} B E s}
    {a : q.Emission} (u : Assembly q a) (x : q.Arcs)

/-- The bound on the plan precedes the branch. No new comparison
matrix or choice of affine functions is needed at the landing. The
readiness region can be enlarged to contain the final compact window. -/
theorem Assembly.diagonal_of_home {N₀ : ℕ} (bound : u.fee ≤ N₀)
    (v : GradePresentation.Equations (E := E) (u.atArcs x)
      (fun ℓ p => u.atArcs (q.arcsAt ℓ p)))
    (ℓ : PrescribedBranch ℂ) (w : EmbeddingReturn E.1)
    (ready : (u.atArcs (q.arcsAt ℓ w)).Home ℓ
      (a.direct ℓ (atLanding w)) (a.direct ℓ (atLanding w))) :
    let y := a.direct ℓ (atLanding w)
    (∀ z, y z = placed 1 (y z)) ∧ (∀ z, (y z).B.L < N₀ + 1) ∧
      ∀ b θ, ∃ s τ, Source.AtAngles ℓ b θ s τ ∧
        (onArcs (u.atArcs x).V (v.arcs ℓ w)).Hit (RingHom.id ℂ)
          s τ (y (DiagramBounds.pair b θ)) := by
  have small := Nat.lt_succ_of_le ((u.bright_at (q.arcsAt ℓ w)).1.width.trans bound)
  obtain ⟨home, width, hit⟩ := ready.diagonal_angles small
  refine ⟨home, width, fun b θ => ?_⟩
  obtain ⟨s, τ, angles, hv⟩ := hit b θ
  exact ⟨s, τ, angles, (v.reads ℓ w).1.hit hv⟩

/-- Specialization when the original request regions already suffice. -/
theorem Assembly.diagonal {N₀ : ℕ} (bound : u.fee ≤ N₀)
    (v : GradePresentation.Equations (E := E) (u.atArcs x)
      (fun ℓ p => u.atArcs (q.arcsAt ℓ p)))
    (ℓ : PrescribedBranch ℂ) (w : EmbeddingReturn E.1)
    (fits : ∀ j, ∃ m, ((q.ask j).gradeAt ℓ w).Fits m (ℓ.S true) (M5.rootAngle ℓ)) :
    let y := a.direct ℓ (atLanding w)
    (∀ z, y z = placed 1 (y z)) ∧ (∀ z, (y z).B.L < N₀ + 1) ∧
      ∀ b θ, ∃ s τ, Source.AtAngles ℓ b θ s τ ∧
        (onArcs (u.atArcs x).V (v.arcs ℓ w)).Hit (RingHom.id ℂ)
          s τ (y (DiagramBounds.pair b θ)) :=
  u.diagonal_of_home x bound v ℓ w (u.on_diagonal ℓ w fits)

end Requests

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
