import SectionConjecture.LogBound.SeedEstimates.ProjectedTurn
import SectionConjecture.LogBound.SeedEstimates.RequestCoeffs

/-!
# The marked sections underneath an ordered tuple

Trmark 189–211 and 372–378. Retain the actual passes and nearby
markings when presenting the affine sections on the last desk.
In particular the two ends of an arithmetic comparison are fixed
without making any choice of a point in the punctured line.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Transport Period Matrix VariationTuple HodgeBounds HodgeBounds.FourierGates
open RootedSweep
open scoped Classical

variable {H : Hall} {O : VariationTuple} {n : FI}

structure SectionPorts (H : Hall) (O : VariationTuple) where
  face (j : O.J) : Pass H (O.B j).D
  near (j : O.J) : HodgeMetric.NearbyMark (O.B j)
  slope (j : O.J) : (O.t j).ι → H.A

namespace SectionPorts

variable (d : SectionPorts H O)

def arcs (y : H.Mark) (j : O.J) : Arc (O.B j) :=
  (d.near j).arc ((d.face j).lift y) (H.eval y ∘ d.slope j)

def home (y : H.Mark) : O.Mark := fun j => (d.arcs y j).home

variable [Tangent.Current]

def route (q : EmbeddingReturn H) : O.Route (d.home q.x) (d.home q.y) :=
  fun j => (d.near j).funnel.up _ _ (q.pass (d.face j)).route

omit [Tangent.Current] in
theorem base_eval (y : H.Mark) (j : O.J) (i : (O.t j).ι) :
    H.eval y ((d.face j).ψ ((O.B j).face.X i)) = (d.arcs y j).b i :=
  (RingHom.congr_fun ((d.face j).eval_lift y) _).symm

end SectionPorts

namespace GradePresentation

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop} {E : Subtype P}

/-- The same sections supply the chart equations and the arithmetic turn. -/
def Carries (A : GradePresentation n) (U : EmbeddingReturn E.1 → PointComparison n)
    (X : PrescribedBranch ℂ → EmbeddingReturn E.1 → GradePresentation n) : Prop :=
  ∃ d : SectionPorts E.1 A.O,
    (∀ ℓ p, ReadsOn A.V (d.arcs p.y) (X ℓ p).V) ∧
    ∀ q, Motion.liftTurn (A.V.tr (d.route q)) = (U q).move 0

end GradePresentation

variable {K : IntermediateField ℚ ℂ} {P : Desk K → Prop} {D E : Subtype P}

theorem RefinementChain.back_pass (l : RefinementChain D E) :
    ∃ f : Pass E.1 D.1, ∀ p : EmbeddingReturn E.1, l.back p = p.pass f := by
  induction l with
  | nil => exact ⟨Pass.id _, fun _ => rfl⟩
  | @step D E F i r ih =>
    obtain ⟨f, hf⟩ := ih
    let g := Desk.arrow (show D.1 ≤ E.1 from i)
    exact ⟨g.comp f, fun p => congrArg (fun t => EmbeddingReturn.pass t g) (hf p)⟩

variable [Tangent.Current] {d : Subtype P} {N : Generators d} {B : Tests N}

theorem PairRequest.carries (r : PairRequest B E) (x : r.Arcs) :
    (r.presentation x).Carries (E := E)
      (fun q => (r.Y.shot (r.mark q)).tensor (r.Y.shot (r.mark q)).dual)
      (fun ℓ p => r.presentation (r.targetArcs ℓ p)) := by
  obtain ⟨f, hf⟩ := r.chain.back_pass
  let g := (r.w.j.comp r.f).comp f
  let O := r.Y.flower.limb x.1
  let U := r.Y.flower.limb x.2
  let a : ∀ j, ((O.join U).t j).ι → E.1.A
    | .inl _ => Pi.single r.axis (f.ψ r.slope)
    | .inr _ => 0
  let w : SectionPorts E.1 (O.join U) :=
    ⟨fun | .inl _ => g | .inr _ => g, fun | .inl _ => r.Y.b | .inr _ => r.Y.b, a⟩
  refine ⟨w, ?_, ?_⟩
  · intro ℓ p
    have eq : r.targetArcs ℓ p = (w.arcs p.y (.inl ()), w.arcs p.y (.inr ())) := by
      unfold targetArcs gradeAt
      rw [hf]
      erw [M5.grade_left r.w r.f r.axis r.slope ℓ (p.pass f),
        M5.grade_right r.w r.f r.axis r.slope ℓ (p.pass f)]
      have l : E.1.eval p.y ∘ Pi.single r.axis (f.ψ r.slope) =
          ((Pi.single r.axis (r.D.1.eval (f.lift p.y) r.slope) : r.Y.ι → ℂ)) := by
        rw [f.eval_lift]
        exact funext fun i => Pi.apply_single (fun _ => E.1.eval p.y)
          (fun _ => map_zero _) r.axis (f.ψ r.slope) i
      have z : E.1.eval p.y ∘ (0 : r.Y.ι → E.1.A) = 0 := funext fun _ => map_zero _
      erw [← l, ← z]
      rfl
    have e : w.arcs p.y = sumArcs O U (fun _ => (r.targetArcs ℓ p).1)
        (fun _ => (r.targetArcs ℓ p).2) := by
      rw [eq]
      funext j
      rcases j with (_|_) <;> rfl
    erw [e]
    exact ReadsOn.pair r.selected.readiness.2 x.1 x.2 _ _
  · intro q
    have e : q.pass g = r.mark q := by unfold mark; rw [hf]; rfl
    let h := r.selected.readiness.2.good.integral
    let u := h.trZ _ _ (r.Y.b.funnel.up _ _ (q.pass g).route)
    change Motion.liftTurn (glTens (u, glDual u)) = _
    rw [Motion.liftTurn, map_glTens, map_glDual, PointComparison.move_tensor,
      PointComparison.move_dual, ← e, ← detector_zero r.Y h]
    rfl

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
