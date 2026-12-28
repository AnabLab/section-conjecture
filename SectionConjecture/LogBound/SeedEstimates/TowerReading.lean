import SectionConjecture.LogBound.SeedEstimates.RequestTower
import SectionConjecture.LogBound.SeedEstimates.RequestWindow

/-!
# A window for both the analytic readings and the exact diagonal hits

Trmark 155–220 and trwindow 92–116. On the actual model use the
chart selected before the return or its angles. Readiness at the
landing may use an enlarged compact region.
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
    [Algebra.IsAlgebraic ℚ k] [CommRing L] [CommRing R] {g : ℕ}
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

set_option maxHeartbeats 400000 in
/-- The hits and the disk are on the same presentation, with the
same recorded slopes. The cost bound reserves one unit of room. -/
theorem TowerPlan.reading_window {J : Type} {w : J → L} {s₀ : Set L} {t₀ : Set R}
    (D : OrderedTuple (p := p) (q := e) (O₀) σ hz w (tupleBase (O₀) p (base₀) (slope₀))
      (tupleCoeffs (O₀) (base₀) (slope₀) ∪ s₀) t₀ plan.formula)
    (cost : u.fee ≤ M₀) (hf : f.Etale) :
    letI : Algebra D.M.A.R[X] D.hall.A := D.M.D.param
    ∃ (Z : Set (TupleIndex (O₀) → ℂ)) (χ : (Fin g → ℂ) → D.M.A.R →+* ℂ) (ε δ r : ℝ),
      0 < ε ∧ 0 < δ ∧ 0 < r ∧ χ 0 = D.base.point.comp D.M.A.incl ∧
      (∀ a : D.M.A.R, ContinuousOn (fun v => χ v a) (closedBall 0 ε)) ∧
      (∀ v ∈ closedBall 0 ε,
        (∀ j, χ v (D.M.A.chart (MvPolynomial.X j)) = z₀ (f (MvPolynomial.X j)) + v j) ∧
        ((χ v).comp D.M.D.ev).comp (algebraMap D.hall.E D.hall.A) = algebraMap D.hall.E ℂ ∧
        Nonempty (CuspLine.DiskLift (J := D.hall) D.M.D.ev D.M.line D.u (χ v) Z δ)) ∧
      ∀ (b : (Fin g → ℂ) → L →+* ℂ) (η : ℝ), b 0 = z₀ →
      (∀ v ∈ closedBall 0 η, ∀ j, b v (f (MvPolynomial.X j)) = z₀ (f (MvPolynomial.X j)) + v j) →
      (∀ a : L, ContinuousOn (fun v => b v a) (closedBall 0 η)) →
      ∀ v ∈ closedBall 0 ε, v ∈ closedBall 0 η → ∀ (p₀ : EmbeddingReturn E.1),
      E.1.eval p₀.y = (b v).comp h → ∀ (ℓ : PrescribedBranch ℂ),
        let y := a.direct ℓ (atLanding p₀)
        (u.atArcs (q.arcsAt ℓ p₀)).Home ℓ y y →
        let α := plan.eqs.arcs ℓ p₀
        ReadsTuple (J := D.hall) (R := D.M.A.R) (withArcs (O₀) α) D.u (χ v) ∧
        Nonempty (TupleDisk (O := withArcs (O₀) α) (J := D.hall)
          D.u D.legs.arm D.zero D.M.D.ev Z r δ ℓ.d) ∧
        (∀ z, y z = placed 1 (y z)) ∧ (∀ z, (y z).B.L < M₀ + 1) ∧
        ∀ b θ, ∃ s τ, Source.AtAngles ℓ b θ s τ ∧
          (onArcs (V₀) α).Hit (RingHom.id ℂ) s τ (y (DiagramBounds.pair b θ)) := by
  let : Algebra D.M.A.R[X] D.hall.A := D.M.D.param
  have all := plan.eqs.window h D Set.subset_union_left (fun _ _ => rfl) plan.centre hf
  have atZ := all.choose_spec
  have atχ := atZ.choose_spec
  have atε := atχ.choose_spec
  have atδ := atε.choose_spec
  have atR := atδ.choose_spec
  refine ⟨all.choose, atZ.choose, atχ.choose, atε.choose, atδ.choose,
    atR.1, atR.2.1, atR.2.2.1, atR.2.2.2.1, atR.2.2.2.2.1, atR.2.2.2.2.2.1, ?_⟩
  intro b η hb hc hcont v hv hv' p₀ hp ℓ y ready α
  have both := atR.2.2.2.2.2.2 b η hb hc hcont v hv hv' p₀ hp ℓ
  exact ⟨both.1, both.2 ℓ.d, u.diagonal_of_home q.template cost plan.eqs ℓ p₀ ready⟩

end Requests
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
