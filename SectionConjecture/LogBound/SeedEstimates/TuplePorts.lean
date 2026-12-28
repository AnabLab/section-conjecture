import SectionConjecture.LogBound.SeedEstimates.SectionPorts

/-!
# Arithmetic returns of all the ordered occurrences

For trmark 189–211, read the same marked sections at both ends
of the comparison. Dual and tensor are taken on the prescribed
lattices, before any change of frame or reduction.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Transport Period Matrix VariationTuple HodgeBounds HodgeBounds.FourierGates
open RootedSweep

universe z v

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop} {d E : Subtype P}
    {N : Generators d} {B : Tests N}

namespace GradePresentation.Carries

variable {m n : FI} {A : GradePresentation m} {C : GradePresentation n}
    {U : EmbeddingReturn E.1 → PointComparison m} {V : EmbeddingReturn E.1 → PointComparison n}
    {X : PrescribedBranch ℂ → EmbeddingReturn E.1 → GradePresentation m}
    {Y : PrescribedBranch ℂ → EmbeddingReturn E.1 → GradePresentation n}

theorem unit : Carries (E := E) .unit (fun _ => PointComparison.unit) (fun _ _ => .unit) := by
  let t : SectionPorts E.1 GradePresentation.unit.O :=
    ⟨fun j => (nomatch j), fun j => (nomatch j), fun j => (nomatch j)⟩
  refine ⟨t, fun _ _ => ?_, fun q => ?_⟩
  · have e : ∀ y, t.arcs y = GradePresentation.unit.O.a :=
      fun _ => funext fun j => (nomatch j)
    erw [e]
    exact ReadsOn.same _
  · change Motion.liftTurn (1 : GL Unit ℤ_[2]) = _
    rw [Motion.liftTurn, _root_.map_one, PointComparison.move_unit]

theorem dual (h : A.Carries (E := E) U X) :
    A.dual.Carries (E := E) (fun p => (U p).dual) (fun ℓ p => (X ℓ p).dual) := by
  obtain ⟨t, showArc, act⟩ := h
  refine ⟨t, fun ℓ p => (showArc ℓ p).dual, fun q => ?_⟩
  change Motion.liftTurn (glDual (A.V.tr (t.route q))) = _
  rw [Motion.liftTurn, map_glDual, PointComparison.move_dual, ← act]

theorem tensor (h : A.Carries (E := E) U X) (k : C.Carries (E := E) V Y) :
    (A.tensor C).Carries (E := E) (fun p => (U p).tensor (V p))
      (fun ℓ p => (X ℓ p).tensor (Y ℓ p)) := by
  obtain ⟨s, hs, x⟩ := h
  obtain ⟨t, ht, y⟩ := k
  let w : SectionPorts E.1 (A.O.join C.O) :=
    ⟨fun | .inl j => s.face j | .inr j => t.face j,
     fun | .inl j => s.near j | .inr j => t.near j,
     fun | .inl j => s.slope j | .inr j => t.slope j⟩
  refine ⟨w, fun ℓ p => ?_, fun q => ?_⟩
  · have e : w.arcs p.y = sumArcs A.O C.O (s.arcs p.y) (t.arcs p.y) := by
      funext j
      cases j <;> rfl
    erw [e]
    exact (hs ℓ p).tensor (ht ℓ p)
  · change Motion.liftTurn (glTens (A.V.tr (s.route q), C.V.tr (t.route q))) = _
    rw [Motion.liftTurn, map_glTens, PointComparison.move_tensor, ← x, ← y]

end GradePresentation.Carries

/-- Use these equations in the ordered tower. The arc with the stated
home is available directly, without extracting a new existential witness. -/
def SectionPorts.equations {n : FI} {A : GradePresentation n}
    {X : PrescribedBranch ℂ → EmbeddingReturn E.1 → GradePresentation n}
    (t : SectionPorts E.1 A.O)
    (read : ∀ ℓ p, ReadsOn A.V (t.arcs p.y) (X ℓ p).V) :
    GradePresentation.Equations (E := E) A X where
  base j i := (t.face j).ψ ((A.O.B j).face.X i)
  slope := t.slope
  chosen ℓ p := ⟨t.arcs p.y, read ℓ p, t.base_eval p.y, fun _ _ => rfl⟩

namespace Requests

variable {s : Input E.1.A (EmbeddingReturn E.1)} {q : Requests.{z,v} B E s} {a : q.Emission}

theorem Assembly.carries (u : Assembly q a) (x : q.Arcs) :
    (u.atArcs x).Carries (E := E) s.shot (fun ℓ p => u.atArcs (q.arcsAt ℓ p)) := by
  induction u with
  | pair r =>
    suffices ∀ e : r.frame = r.input.n,
        GradePresentation.Carries (E := E) (e ▸ r.presentation (x ())) r.input.shot
          (fun ℓ p => e ▸ r.presentation (r.targetArcs ℓ p)) from this r.frame_eq
    rw [r.input_eq]
    exact fun _ => r.carries (x ())
  | unit => exact GradePresentation.Carries.unit
  | dual _ ih => exact (ih x).dual
  | tensor _ _ ih jh =>
    exact (ih fun j => x (.inl j)).tensor (jh fun j => x (.inr j))

end Requests
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
