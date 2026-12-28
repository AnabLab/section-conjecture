import SectionConjecture.LogBound.SeedEstimates.OrderedLift

/-!
# Ordered reading with the prescribed mark on a common motion

Trmark 155–220. The point at which the disk is based fixes the
local inverse. Use the same continuation at every displacement,
independently of branch and angle.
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

/-- The disk radii work for all displacements in the common ball,
with no new choice of mark at any of them. -/
def TowerPlan.AtLanding {J : Type} {w : J → L} {s₀ : Set L} {t₀ : Set R}
    (D : OrderedTuple (p := p) (q := e) (O₀) σ hz w (tupleBase (O₀) p (base₀) (slope₀))
      (tupleCoeffs (O₀) (base₀) (slope₀) ∪ s₀) t₀ plan.formula)
    (pt : D.base.B →+* ℂ) (b : (Fin g → ℂ) → D.base.B →+* ℂ) (η : ℝ)
    (p₀ : ↥(closedBall (0 : Fin g → ℂ) η) → EmbeddingReturn E.1) : Prop :=
    letI : Algebra D.M.A.R[X] D.hall.A := D.M.D.param
    ∃ (Z : Set (TupleIndex (O₀) → ℂ)) (χ : (Fin g → ℂ) → D.M.A.R →+* ℂ) (ε δ r : ℝ),
      0 < ε ∧ 0 < δ ∧ 0 < r ∧ χ 0 = pt.comp D.M.A.incl ∧
      (∀ a : D.M.A.R, ContinuousOn (fun v => χ v a) (closedBall 0 ε)) ∧
      (∀ v ∈ closedBall 0 ε,
        (∀ j, χ v (D.M.A.chart (MvPolynomial.X j)) =
          pt (D.base.base (f (MvPolynomial.X j))) + v j) ∧
        ((χ v).comp D.M.D.ev).comp (algebraMap D.hall.E D.hall.A) = algebraMap D.hall.E ℂ ∧
        Nonempty (CuspLine.DiskLift (J := D.hall) D.M.D.ev D.M.line D.u (χ v) Z δ)) ∧
      ∀ v ∈ closedBall 0 ε, ∀ hv : v ∈ closedBall 0 η,
      χ v = (b v).comp D.M.A.incl ∧
      ∀ (ℓ : PrescribedBranch ℂ),
        let p₁ := p₀ ⟨v, hv⟩
        let y := a.direct ℓ (atLanding p₁)
        (u.atArcs (q.arcsAt ℓ p₁)).Home ℓ y y →
        let α := plan.eqs.arcs ℓ p₁
        ReadsTuple (J := D.hall) (R := D.M.A.R) (withArcs (O₀) α) D.u (χ v) ∧
        Nonempty (TupleDisk (O := withArcs (O₀) α) (J := D.hall)
          D.u D.legs.arm D.zero D.M.D.ev Z r δ ℓ.d) ∧
        (∀ z, y z = placed 1 (y z)) ∧ (∀ z, (y z).B.L < M₀ + 1) ∧
        ∀ b θ, ∃ s τ, Source.AtAngles ℓ b θ s τ ∧
          (onArcs (V₀) α).Hit (RingHom.id ℂ) s τ (y (DiagramBounds.pair b θ))

set_option maxHeartbeats 400000 in
/-- Restrict the ordered window to the selected family of marks. -/
theorem TowerPlan.at_landing {J : Type} {w : J → L} {s₀ : Set L} {t₀ : Set R}
    (D : OrderedTuple (p := p) (q := e) (O₀) σ hz w (tupleBase (O₀) p (base₀) (slope₀))
      (tupleCoeffs (O₀) (base₀) (slope₀) ∪ s₀) t₀ plan.formula)
    (pt : D.base.B →+* ℂ) (win : plan.WindowOver D pt)
    (b : (Fin g → ℂ) → D.base.B →+* ℂ) (η : ℝ)
    (p₀ : ↥(closedBall (0 : Fin g → ℂ) η) → EmbeddingReturn E.1)
    (start : b 0 = pt)
    (coord : ∀ v ∈ closedBall 0 η, ∀ j, b v (D.base.base (f (MvPolynomial.X j))) =
      pt (D.base.base (f (MvPolynomial.X j))) + v j)
    (cont : ∀ a : D.base.B, ContinuousOn (fun v => b v a) (closedBall 0 η))
    (reads : ∀ v, E.1.eval (p₀ v).y = (b v.val).comp (D.base.base.comp h)) :
    plan.AtLanding D pt b η p₀ := by
  let : Algebra D.M.A.R[X] D.hall.A := D.M.D.param
  unfold TowerPlan.WindowOver at win
  unfold TowerPlan.AtLanding
  have atZ := win.choose_spec
  have atχ := atZ.choose_spec
  have atε := atχ.choose_spec
  have atδ := atε.choose_spec
  have atR := atδ.choose_spec
  refine ⟨win.choose, atZ.choose, atχ.choose, atε.choose, atδ.choose,
    atR.1, atR.2.1, atR.2.2.1, atR.2.2.2.1, atR.2.2.2.2.1, atR.2.2.2.2.2.1, ?_⟩
  intro v hv hv'
  have run := atR.2.2.2.2.2.2 b η start coord cont v hv hv'
  exact ⟨run.1, run.2 (p₀ ⟨v, hv'⟩) (reads ⟨v, hv'⟩)⟩

end Requests
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
