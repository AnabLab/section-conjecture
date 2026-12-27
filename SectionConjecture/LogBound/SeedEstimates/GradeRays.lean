import SectionConjecture.LogBound.SeedEstimates.MovingGrades
import OAI.AlgebraicGeometry.ZilberPink.Tangent.RootDiagram

/-!
# The two rays at one chosen cusp root

Trmark 214–218 and 389–394. Read the endpoint on the root cover from
the full logarithm, including the integral turn. A paired grade uses
the same logarithm on the two displaced rays.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.Displaced

open OAI.AlgebraicGeometry.ZilberPink Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates

namespace RayLift

variable {E : IntermediateField ℚ ℂ} {ι : Type} [FiniteDimensional ℚ E] [Finite ι]
    {B : BoundaryPair E ι} {a : Arc B} {φ : ℂ →+* ℂ} {s τ : ℂ}
    (v : a.RayLift φ s τ)

/-- The ray used at the destination of the arithmetic route. -/
def diagram : B.edge.RootDiagram :=
  ⟨v.x.toRingHom, (B.U.loc v.mark).toRingHom, v.ray, v.runs⟩

/-- The chosen root at the endpoint, on every finite cover. -/
theorem cap_one (e : ℕ+) :
    ((diagram v).cap e).point 1 (Tangent.Root.u B.edge.t e) = Puiseux.q (τ / e.val) := by
  rw [Tangent.Edge.RootDiagram.cap_u, Tangent.Edge.RootDiagram.pulse,
    ite_eq_right (diagram v).arrives]
  change Puiseux.q (rayLog τ 1 / e.val) = _
  simp [rayLog]

end RayLift

namespace Grade

local instance : HodgeMetric.Rules := HodgeMetric.rules

variable [Tangent.Current] {n : Type} [Fintype n] [DecidableEq n]
    {g : Grade n} {N : ℕ} {S : ℝ} {arg : Spin → ℝ}

/-- Both notes are values on lifts of the stated directions, before tensoring. -/
theorem Fits.lifts (h : g.Fits N S arg) (θ : Spin) :
    let s := swirl S θ
    let τ := g.phase s (arg θ)
    let j := g.turn s (arg θ)
    ∃ (l : (g.X.b.arc g.p.x g.left).RayLift g.p.φ s (τ + j))
      (r : (g.X.b.arc g.p.x g.right).RayLift g.p.φ s (τ + j)),
      g.X.note g.p (g.p.φ ∘ g.left) s τ j = g.X.V.vine.value l ∧
      g.X.note g.p (g.p.φ ∘ g.right) s τ j = g.X.V.vine.value r := by
  obtain ⟨d, u, t, _, good, ready, hl, hr, hS, ht, hq⟩ := h
  obtain ⟨hq, hz⟩ := hq θ
  have hs : ‖swirl S θ‖ < Real.exp (-(g.X.K * u)) := by
    rw [norm_swirl]
    exact Real.exp_lt_exp.mpr (neg_lt_neg hS)
  let j := g.turn (swirl S θ) (arg θ)
  obtain ⟨l, el⟩ := (receipt good ready hl hs ht hq hz j).hit g.left rfl
  obtain ⟨r, er⟩ := (receipt good ready hr hs ht hq hz j).hit g.right rfl
  exact ⟨l, r, el, er⟩

/-- The grade is the tensor of the left value with the dual right value,
and both rays land on the prescribed cusp root. -/
theorem Fits.hits (h : g.Fits N S arg) (θ : Spin) {e : ℕ+} {z : ℂ}
    (hz : Puiseux.q ((g.phase (swirl S θ) (arg θ) + g.turn (swirl S θ) (arg θ)) / e.val) = z) :
    let s := swirl S θ
    let α := arg θ
    let τ := g.phase s α + g.turn s α
    ∃ (l : (g.X.b.arc g.p.x g.left).RayLift g.p.φ s τ)
      (r : (g.X.b.arc g.p.x g.right).RayLift g.p.φ s τ),
      g.mark s α = (g.X.V.vine.value l).tensor (g.X.V.vine.value r).dual ∧
      ((RayLift.diagram l).cap e).point 1 (Tangent.Root.u g.X.B.edge.t e) = z ∧
      ((RayLift.diagram r).cap e).point 1 (Tangent.Root.u g.X.B.edge.t e) = z := by
  obtain ⟨l, r, el, er⟩ := h.lifts θ
  refine ⟨l, r, ?_, (RayLift.cap_one l e).trans hz, (RayLift.cap_one r e).trans hz⟩
  rw [mark, el, er]

end Grade

end SectionConjecture.LogBound.SeedEstimates.Displaced
