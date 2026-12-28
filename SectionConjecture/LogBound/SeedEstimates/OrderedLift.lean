import SectionConjecture.LogBound.SeedEstimates.RequestTower
import SectionConjecture.LogBound.GeneratingLine.PointWindow
import SectionConjecture.LogBound.GeneratingLine.PointReading

/-!
# The actual mark of the common spread in an ordered tower

Trmark 155–220. Start the motion at a specified lift on the final
common spread. Compare the rational section at every displacement
before using the marked return and its angles at the terminal one.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Transport Period Matrix FlagGeneration.CurveDetection HodgeBounds HodgeBounds.FourierGates
open RootedSweep GeneratingLine MarkedCharts.HallFrames Polynomial
open SectionConjecture.LogBound.LegendreBlock
open scoped Classical

universe z v

variable {K : IntermediateField ℚ ℂ} {P : Desk K → Prop} {d E : Subtype P}
    [Tangent.Current] {N : Generators d} {B : Tests N}

namespace Requests

variable {s : Input E.1.A (EmbeddingReturn E.1)} {q : Requests.{z,v} B E s}
    {a : q.Emission} {u : Assembly q a}
    {k L R : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [CommRing L] [CommRing R] {g : ℕ}
    {f : MvPolynomial (Fin g) k →+* L} {p : L[X] →+* R}
    {e : R →+* L} {z₀ : L →+* ℂ}
    {σ : k →+* ℂ} {hz : ∀ i : k, z₀ (f (MvPolynomial.C i)) = σ i}
    {h : E.1.A →+* L} {M₀ : ℕ}
    (plan : TowerPlan (p := p) (e := e) u σ hz h (M₀ + 1))

local notation "O₀" => GradePresentation.O (u.atArcs q.template)
local notation "V₀" => GradePresentation.V (u.atArcs q.template)

open Metric ArchSlice.Wire.Letters

local notation "base₀" => fun j => h ∘ plan.eqs.base j
local notation "slope₀" => fun j => h ∘ plan.eqs.slope j

/-- A single local window valid for every later displacement and branch. -/
def TowerPlan.WindowOver {J : Type} {w : J → L} {s₀ : Set L} {t₀ : Set R}
    (D : OrderedTuple (p := p) (q := e) (O₀) σ hz w (tupleBase (O₀) p (base₀) (slope₀))
      (tupleCoeffs (O₀) (base₀) (slope₀) ∪ s₀) t₀ plan.formula)
    (pt : D.base.B →+* ℂ) : Prop :=
    letI : Algebra D.M.A.R[X] D.hall.A := D.M.D.param
    ∃ (Z : Set (TupleIndex (O₀) → ℂ)) (χ : (Fin g → ℂ) → D.M.A.R →+* ℂ) (ε δ r : ℝ),
      0 < ε ∧ 0 < δ ∧ 0 < r ∧ χ 0 = pt.comp D.M.A.incl ∧
      (∀ a : D.M.A.R, ContinuousOn (fun v => χ v a) (closedBall 0 ε)) ∧
      (∀ v ∈ closedBall 0 ε,
        (∀ j, χ v (D.M.A.chart (MvPolynomial.X j)) =
          pt (D.base.base (f (MvPolynomial.X j))) + v j) ∧
        ((χ v).comp D.M.D.ev).comp (algebraMap D.hall.E D.hall.A) = algebraMap D.hall.E ℂ ∧
        Nonempty (CuspLine.DiskLift (J := D.hall) D.M.D.ev D.M.line D.u (χ v) Z δ)) ∧
      ∀ (b : (Fin g → ℂ) → D.base.B →+* ℂ) (η : ℝ), b 0 = pt →
      (∀ v ∈ closedBall 0 η, ∀ j, b v (D.base.base (f (MvPolynomial.X j))) =
        pt (D.base.base (f (MvPolynomial.X j))) + v j) →
      (∀ a : D.base.B, ContinuousOn (fun v => b v a) (closedBall 0 η)) →
      ∀ v ∈ closedBall 0 ε, v ∈ closedBall 0 η →
      χ v = (b v).comp D.M.A.incl ∧
      ∀ p₀ : EmbeddingReturn E.1,
      E.1.eval p₀.y = (b v).comp (D.base.base.comp h) → ∀ (ℓ : PrescribedBranch ℂ),
        let y := a.direct ℓ (atLanding p₀)
        (u.atArcs (q.arcsAt ℓ p₀)).Home ℓ y y →
        let α := plan.eqs.arcs ℓ p₀
        ReadsTuple (J := D.hall) (R := D.M.A.R) (withArcs (O₀) α) D.u (χ v) ∧
        Nonempty (TupleDisk (O := withArcs (O₀) α) (J := D.hall)
          D.u D.legs.arm D.zero D.M.D.ev Z r δ ℓ.d) ∧
        (∀ z, y z = placed 1 (y z)) ∧ (∀ z, (y z).B.L < M₀ + 1) ∧
        ∀ b θ, ∃ s τ, Source.AtAngles ℓ b θ s τ ∧
          (onArcs (V₀) α).Hit (RingHom.id ℂ) s τ (y (DiagramBounds.pair b θ))

set_option maxHeartbeats 400000 in
/-- For the chosen point, fix the chart and its three radii before the
common motion, the returning mark, the branch or the root order. -/
theorem TowerPlan.window_over {J : Type} {w : J → L} {s₀ : Set L} {t₀ : Set R}
    (D : OrderedTuple (p := p) (q := e) (O₀) σ hz w (tupleBase (O₀) p (base₀) (slope₀))
      (tupleCoeffs (O₀) (base₀) (slope₀) ∪ s₀) t₀ plan.formula)
    (cost : u.fee ≤ M₀) (pt : D.base.B →+* ℂ)
    (hpt : ∀ x : k, pt (D.base.base (f (MvPolynomial.C x))) = σ x) :
    plan.WindowOver D pt := by
  unfold TowerPlan.WindowOver
  let : Algebra D.M.A.R[X] D.hall.A := D.M.D.param
  have win := D.window_at plan.centre pt hpt
  have atZ := win.choose_spec
  have atχ := atZ.choose_spec
  have atε := atχ.choose_spec
  have atδ := atε.choose_spec
  have atR := atδ.choose_spec
  refine ⟨win.choose, atZ.choose, atχ.choose, atε.choose, atδ.choose,
    atR.1, atR.2.1, atR.2.2.1, atR.2.2.2.1, atR.2.2.2.2.1, atR.2.2.2.2.2.1, ?_⟩
  intro b η hb₀ move cb v hv hv'
  have anchor : atZ.choose 0 = (b 0).comp D.M.A.incl :=
    atR.2.2.2.1.trans (congrArg (fun t : D.base.B →+* ℂ => t.comp D.M.A.incl) hb₀.symm)
  have compare := D.reads_over (base₀) (slope₀) Set.subset_union_left
    (fun _ _ => rfl) atZ.choose b anchor atR.2.2.2.2.1 cb
    (fun x hx hx' j => ((atR.2.2.2.2.2.1 x hx).1 j).trans (move x hx' j).symm) v hv hv'
  refine ⟨compare.1, ?_⟩
  intro p₀ hp ℓ y ready
  have hread := (plan.eqs.reads ℓ p₀).2
  exact ⟨compare.2 (plan.eqs.arcs ℓ p₀)
    (fun j i => (RingHom.congr_fun hp.symm (plan.eqs.base j i)).trans (hread.1 j i))
    (fun j i => (RingHom.congr_fun hp.symm (plan.eqs.slope j i)).trans (hread.2 j i)),
    atR.2.2.2.2.2.2 (plan.eqs.arcs ℓ p₀) ℓ.d,
    u.diagonal_of_home q.template cost plan.eqs ℓ p₀ ready⟩

end Requests
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
