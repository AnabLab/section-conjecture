import SectionConjecture.LogBound.SeedEstimates.FrameVisits
import SectionConjecture.LogBound.SeedEstimates.TowerReading

/-!
# Read the tower on the original marked family

Trwindow 92–116 and trmark 155–220. Keep the same horizontal map
through the step on the issued table. The landing uses the original
grade and the displacement of that table on this very map.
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

open Metric ArchSlice.Wire.Letters

open ArchSlice Transport.PeriodCalibration
open OAI.AlgebraicGeometry.ZilberPink MarkedCharts

omit [Tangent.Current] in
private theorem cover_id (X : Type) [TopologicalSpace X] [T2Space X] :
    IsCoveringMap (id : X → X) := by
  intro x
  apply IsClosedMap.id.isEvenlyCovered_of_openPartialHomeomorph (Set.finite_singleton x)
  intro y _
  exact ⟨(Homeomorph.refl X).toOpenPartialHomeomorph, Set.mem_univ y, rfl⟩

variable {J : Type} {w : J → L} {s₀ : Set L} {t₀ : Set R}
    (D : OrderedTuple (p := p) (q := e) (GradePresentation.O (u.atArcs q.template)) σ hz w
      (tupleBase (GradePresentation.O (u.atArcs q.template)) p
        (fun j => h ∘ plan.eqs.base j) (fun j => h ∘ plan.eqs.slope j))
      (tupleCoeffs (GradePresentation.O (u.atArcs q.template))
        (fun j => h ∘ plan.eqs.base j) (fun j => h ∘ plan.eqs.slope j) ∪ s₀) t₀ plan.formula)

/-- The named frames on the line of `D`: for the arcs of `u`, the arms of `D` and the canonical
placement on `D.M.line`, at level `M₀ + 1` with determinant `plan.det`. An abbreviation, so
that the binder type of `G` stays short: writing the `.olean` scans the type of every public
theorem, and this type is very large once unfolded. -/
abbrev TowerPlan.Frame (bound : ℕ) :=
  NamedFrame (GradePresentation.V (u.atArcs q.template)) D.legs.arm (π := id)
    (canonical (H := D.hall) D.M.line)
    (M₀ + 1) plan.det bound

variable {bound : ℕ} (G : plan.Frame D bound)
    {Tag : Type} (V : Tag → Set D.hall.Pt)

/-- At the selected ordered tuple we take the full space of markings. -/
abbrev TowerPlan.cover : FrameCover s.n.α (M₀ + 1) bound :=
  G.cover (cover_id _) V

/-- The landing data of `TowerPlan.landings`, under the algebra structure `D.M.D.param` on
`D.hall.A` over the polynomials of `D.M.A.R`. It is a definition so that the type of the theorem
stays short: writing the `.olean` scans the type of every public theorem. -/
def TowerPlan.Landings : Prop :=
  letI : Algebra D.M.A.R[X] D.hall.A := D.M.D.param
  ∃ (Z : Set (TupleIndex (GradePresentation.O (u.atArcs q.template)) → ℂ))
    (χ : (Fin g → ℂ) → D.M.A.R →+* ℂ) (ε δ r : ℝ),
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
      ∀ {A : Region} {τ : qbar →+* ℂ} {wire : Wire ⟨FI.of s.n.α, A⟩ ℓ τ}
        (pt : TablePoint G wire), pt.Motion D.M.D.ev (χ v) →
        ∃ endpt : (plan.cover D G V).Landing ℓ y, endpt.r = r ∧ endpt.δ = δ ∧
          letI : Algebra endpt.R[X] D.hall.A := endpt.param
          Nonempty (pt.Motion endpt.ev endpt.χ)

set_option maxHeartbeats 400000 in
/-- Choose this window before the return and the wire. Every motion
ending at its specified point on the chart gives the landing data
needed for the two angular comparisons with these same radii. -/
theorem TowerPlan.landings
    (cost : u.fee ≤ M₀) (hf : f.Etale) :
    plan.Landings D G V := by
  let : Algebra D.M.A.R[X] D.hall.A := D.M.D.param
  unfold TowerPlan.Landings
  have all := plan.reading_window D cost hf
  have atZ := all.choose_spec
  have atχ := atZ.choose_spec
  have atε := atχ.choose_spec
  have atδ := atε.choose_spec
  have atR := atδ.choose_spec
  refine ⟨all.choose, atZ.choose, atχ.choose, atε.choose, atδ.choose,
    atR.1, atR.2.1, atR.2.2.1, atR.2.2.2.1, atR.2.2.2.2.1, atR.2.2.2.2.2.1, ?_⟩
  intro b η hb hc hcont v hv hv' p₀ hp ℓ y home A τ wire pt step
  have reads := atR.2.2.2.2.2.1 v hv
  have land := atR.2.2.2.2.2.2 b η hb hc hcont v hv hv' p₀ hp ℓ home
  let endpt : (plan.cover D G V).Landing ℓ y :=
    { R := D.M.A.R
      param := D.M.D.param
      ev := D.M.D.ev
      zero := D.M.D.zero
      χ := atZ.choose v
      α := plan.eqs.arcs ℓ p₀
      b := D.u
      Z := all.choose
      r := atδ.choose
      δ := atε.choose
      hδ := atR.2.1
      disk := land.2.1.some
      lift := reads.2.2.some
      fixed := reads.2.1
      arms := land.1
      home := land.2.2.1
      rank := land.2.2.2.1
      hits := land.2.2.2.2 }
  exact ⟨endpt, rfl, rfl, ⟨step⟩⟩

end Requests
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
