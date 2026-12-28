import SectionConjecture.LogBound.SeedEstimates.RequestLift
import SectionConjecture.LogBound.SeedEstimates.RequestTarget
import SectionConjecture.LogBound.SeedEstimates.Rearc

/-!
# Fixed coefficients for the ordered tensor at a plan code

Trmark 155–220. Follow the same refinement chain as the input.
Only the evaluation depends on the return. The affine functions
are chosen on the final desk before the displacement or the root.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Transport Period Matrix VariationTuple HodgeBounds HodgeBounds.FourierGates
open RootedSweep
open scoped Classical

universe z v

variable {K : IntermediateField ℚ ℂ} {P : Desk K → Prop} {d E : Subtype P}
    [Tangent.Current] {N : Generators d} {B : Tests N}

namespace GradePresentation

variable {n m : FI}

/-- Descent coefficients on the original spread. Both equations
use the same marked point as the supplied diagonal hit. Retain the
actual arcs, since their homes determine the two limiting frames. -/
structure Equations (A : GradePresentation n)
    (X : PrescribedBranch ℂ → EmbeddingReturn E.1 → GradePresentation n) where
  base : ∀ j, (A.O.t j).ι → E.1.A
  slope : ∀ j, (A.O.t j).ι → E.1.A
  chosen : ∀ ℓ p, {α : ∀ j, Arc (A.O.B j) // ReadsOn A.V α (X ℓ p).V ∧
    (∀ j i, E.1.eval p.y (base j i) = (α j).b i) ∧
    (∀ j i, E.1.eval p.y (slope j i) = (α j).slope i)}

/-- Forget the specified home when only an affine reading is needed. -/
theorem Equations.eval {A : GradePresentation n}
    {X : PrescribedBranch ℂ → EmbeddingReturn E.1 → GradePresentation n}
    (v : Equations (E := E) A X) (ℓ : PrescribedBranch ℂ) (p : EmbeddingReturn E.1) :
    ∃ α : ∀ j, Arc (A.O.B j), ReadsOn A.V α (X ℓ p).V ∧
      (∀ j i, E.1.eval p.y (v.base j i) = (α j).b i) ∧
      (∀ j i, E.1.eval p.y (v.slope j i) = (α j).slope i) :=
  ⟨_, (v.chosen ℓ p).property⟩

abbrev HasChart (A : GradePresentation n)
    (X : PrescribedBranch ℂ → EmbeddingReturn E.1 → GradePresentation n) : Prop :=
  Nonempty (Equations (E := E) A X)

namespace HasChart

variable {A : GradePresentation n} {C : GradePresentation m}
    {X : PrescribedBranch ℂ → EmbeddingReturn E.1 → GradePresentation n}
    {Y : PrescribedBranch ℂ → EmbeddingReturn E.1 → GradePresentation m}

theorem reindex (e : n = m) (h : HasChart (E := E) A X) :
    HasChart (E := E) (e ▸ A : GradePresentation m) (fun ℓ p => e ▸ X ℓ p) := by
  subst m
  exact h

theorem one : HasChart (E := E) unit (fun _ _ => unit) :=
  ⟨⟨fun j => (nomatch j), fun j => (nomatch j),
    fun _ _ => ⟨_, ReadsOn.same unit.V, fun j => (nomatch j), fun j => (nomatch j)⟩⟩⟩

theorem dual (h : HasChart (E := E) A X) : HasChart (E := E) A.dual (fun ℓ p => (X ℓ p).dual) := by
  obtain ⟨a, b, h⟩ := h
  refine ⟨a, b, fun ℓ p => ?_⟩
  obtain ⟨α, read, h⟩ := h ℓ p
  exact ⟨α, read.dual, h⟩

private def append (O U : VariationTuple) {R : Type}
    (a : ∀ j, (O.t j).ι → R) (a' : ∀ j, (U.t j).ι → R) :
    ∀ j, ((O.join U).t j).ι → R
  | .inl j => a j
  | .inr j => a' j

theorem tensor (h : HasChart (E := E) A X) (k : HasChart (E := E) C Y) :
    HasChart (E := E) (A.tensor C) (fun ℓ p => (X ℓ p).tensor (Y ℓ p)) := by
  obtain ⟨a, b, hx⟩ := h
  obtain ⟨a', b', hy⟩ := k
  refine ⟨append A.O C.O a a', append A.O C.O b b', fun ℓ p => ?_⟩
  obtain ⟨α, l, base, slope⟩ := hx ℓ p
  obtain ⟨β, r, base', slope'⟩ := hy ℓ p
  refine ⟨sumArcs A.O C.O α β, l.tensor r, ?_, ?_⟩
  · rintro (j|j)
    · exact base j
    · exact base' j
  · rintro (j|j)
    · exact slope j
    · exact slope' j

end HasChart
end GradePresentation

namespace PairRequest

variable (q : PairRequest B E) (x : q.Arcs)

/-- Each primitive contributes two named occurrences on one base. -/
theorem chart :
    (q.presentation x).HasChart (E := E)
      (fun ℓ p => q.presentation (q.targetArcs ℓ p)) := by
  let f := q.w.j.comp q.f
  let h := q.chain.extend
  let a (j : q.Y.ι) := h (f.ψ (q.Y.B.face.X j))
  let b : q.Y.ι → E.1.A := Pi.single q.axis (h q.slope)
  let O := q.Y.flower.limb x.1
  let U := q.Y.flower.limb x.2
  let A : ∀ j, ((O.join U).t j).ι → E.1.A
    | .inl _ => a
    | .inr _ => a
  let M : ∀ j, ((O.join U).t j).ι → E.1.A
    | .inl _ => b
    | .inr _ => 0
  refine ⟨A, M, fun ℓ p => ?_⟩
  let y := q.targetArcs ℓ p
  refine ⟨_, ReadsOn.pair q.selected.readiness.2 x.1 x.2 y.1 y.2, ?_, ?_⟩
  · have eq (i : q.Y.ι) : E.1.eval p.y (a i) =
        q.Y.hall.eval (f.lift (q.chain.back p).y) (q.Y.B.face.X i) := by
      rw [f.eval_lift, RingHom.comp_apply]
      exact (q.chain.back_apply p _).symm
    rintro (j|j) i <;> exact eq i
  · rintro (j|j) i
    · refine Eq.trans ?_ (congrFun (M5.grade_left q.w q.f q.axis q.slope ℓ
        (q.chain.back p)).symm i)
      change E.1.eval p.y (b i) = _
      rw [q.chain.back_apply]
      exact Pi.apply_single (fun _ => E.1.eval p.y) (fun _ => map_zero _) q.axis (h q.slope) i
    · exact (map_zero (E.1.eval p.y)).trans (congrFun
        (M5.grade_right q.w q.f q.axis q.slope ℓ (q.chain.back p)).symm i)

end PairRequest

namespace Requests

variable {s : Input E.1.A (EmbeddingReturn E.1)} {q : Requests.{z,v} B E s}
    {a : q.Emission}

/-- The original expression determines the occurrence ordering of the
affine sections and the displacement of the composite presentation. -/
theorem Assembly.chart (u : Assembly q a) (x : q.Arcs) :
    (u.atArcs x).HasChart (E := E) (fun ℓ p => u.atArcs (q.arcsAt ℓ p)) := by
  induction u with
  | pair r => exact GradePresentation.HasChart.reindex r.frame_eq (r.chart (x ()))
  | unit => exact GradePresentation.HasChart.one
  | dual _ ih => exact (ih x).dual
  | tensor _ _ ih jh =>
    exact (ih fun j => x (.inl j)).tensor (jh fun j => x (.inr j))

end Requests

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
