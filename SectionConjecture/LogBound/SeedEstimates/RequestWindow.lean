import SectionConjecture.LogBound.SeedEstimates.RequestArcs
import SectionConjecture.LogBound.GeneratingLine.TupleModel

/-!
# Read the same disk on the marked horizontal spread

Trwindow 92–116, trmark 155–220. The formula and all horizontal
functions have descended already. Choose a chart over the original
point before the displacement, the marked return or its root.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

namespace GradePresentation.Equations

open OAI.AlgebraicGeometry.ZilberPink Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Availability FlagGeneration GeometricDetection
open RootedSweep GeneratingLine MarkedCharts Polynomial Metric Groups HodgeBounds.FourierGates
open scoped Classical

variable {k E R : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [CommRing E] [CommRing R] {g : ℕ}
    {f : MvPolynomial (Fin g) k →+* E} {p : E[X] →+* R}
    {q : R →+* E} {z : E →+* ℂ} {J : Type}
    {F : IntermediateField ℚ ℂ}
    {σ : k →+* ℂ} {hz : ∀ x : k, z (f (MvPolynomial.C x)) = σ x}
    {K₀ : IntermediateField ℚ ℂ} {P : Desk K₀ → Prop} {D : Subtype P}
    [Tangent.Current] {n : FI} {A : GradePresentation n}
    {Y : PrescribedBranch ℂ → EmbeddingReturn D.1 → GradePresentation n}
    (a : Equations (E := D) A Y)
    {w : J → E} {c : TupleIndex A.O → F}
    {b : TupleIndex A.O → R} {s : Set E} {t : Set R} {Q : Formula c (tupleJet A.O F)}
    (h : D.1.A →+* E)

local notation "b₀" => fun j => h ∘ a.base j
local notation "m₀" => fun j => h ∘ a.slope j

set_option maxHeartbeats 400000 in
/-- The conclusion includes the actual affine readings at the specified
mark of the original spread. -/
theorem window [Algebra.IsAlgebraic ℚ k]
    (d : OrderedTuple (p := p) (q := q) A.O σ hz w b s t Q)
    (incl : tupleCoeffs A.O (b₀) (m₀) ⊆ s)
    (line : ∀ j i, b ⟨j, some i⟩ = p (C (h (a.base j i)) + X * C (h (a.slope j i))))
    (hc : algebraMap F ℂ ∘ c = tupleCenter A.O) (hf : f.Etale) :
    letI : Algebra d.M.A.R[X] d.hall.A := d.M.D.param
    ∃ (K : Set (TupleIndex A.O → ℂ)) (χ : (Fin g → ℂ) → d.M.A.R →+* ℂ) (ε δ r : ℝ),
      0 < ε ∧ 0 < δ ∧ 0 < r ∧ χ 0 = d.base.point.comp d.M.A.incl ∧
      (∀ a : d.M.A.R, ContinuousOn (fun v => χ v a) (closedBall 0 ε)) ∧
      (∀ v ∈ closedBall 0 ε,
        (∀ j, χ v (d.M.A.chart (MvPolynomial.X j)) = z (f (MvPolynomial.X j)) + v j) ∧
        ((χ v).comp d.M.D.ev).comp (algebraMap d.hall.E d.hall.A) = algebraMap d.hall.E ℂ ∧
        Nonempty (CuspLine.DiskLift (J := d.hall) d.M.D.ev d.M.line d.u (χ v) K δ)) ∧
      ∀ (u : (Fin g → ℂ) → E →+* ℂ) (η : ℝ), u 0 = z →
      (∀ v ∈ closedBall 0 η, ∀ j, u v (f (MvPolynomial.X j)) = z (f (MvPolynomial.X j)) + v j) →
      (∀ a : E, ContinuousOn (fun v => u v a) (closedBall 0 η)) →
      ∀ v ∈ closedBall 0 ε, v ∈ closedBall 0 η → ∀ (p₀ : EmbeddingReturn D.1),
      D.1.eval p₀.y = (u v).comp h → ∀ (ℓ : PrescribedBranch ℂ),
        ReadsTuple (J := d.hall) (R := d.M.A.R) (withArcs A.O (a.arcs ℓ p₀)) d.u (χ v) ∧
        ∀ e, Nonempty (TupleDisk (O := withArcs A.O (a.arcs ℓ p₀)) (J := d.hall)
          d.u d.legs.arm d.zero d.M.D.ev K r δ e) := by
  let : Algebra d.M.A.R[X] d.hall.A := d.M.D.param
  obtain ⟨K, χ, ε, δ, r, he, hd, hr, ref, cont, coords, disk⟩ := d.window hc
  refine ⟨K, χ, ε, δ, r, he, hd, hr, ref, cont, coords, ?_⟩
  intro u η anchor move cu v hv hv' p₀ eval ℓ
  obtain ⟨hb, hm⟩ := (a.reads ℓ p₀).2
  rw [eval] at hb hm
  exact ⟨d.reads (b₀) (m₀) incl line hf χ ref cont
    (fun v hv => (coords v hv).1) u anchor move cu v hv hv' (a.arcs ℓ p₀) hb hm, disk (a.arcs ℓ p₀)⟩

end GradePresentation.Equations

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
