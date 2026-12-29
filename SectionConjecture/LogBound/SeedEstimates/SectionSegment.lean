import SectionConjecture.LogBound.SeedEstimates.DeskSegment
import SectionConjecture.LogBound.SeedEstimates.StationaryTuple
import SectionConjecture.LogBound.SeedEstimates.SectionPorts

/-!
# Stationary origins along the common displacement

Trmark 194–212 and 426–433. Project the whole segment of the same
desk lift to the ordered detector. At every point the issued base and
slope read the corresponding sections of that desk mark.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine.OrderedTuple

open OAI.AlgebraicGeometry.ZilberPink Transport Tangent Metric
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open RootedSweep MarkedCharts CircleSeed.GeometricTree.Ordinary

variable {k E R : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [CommRing E] [CommRing R] {g : ℕ}
    {f : MvPolynomial (Fin g) k →+* E} {p : Polynomial E →+* R}
    {q : R →+* E} {z : E →+* ℂ} {J : Type}
    {F : IntermediateField ℚ ℂ} {O : VariationTuple}
    {σ : k →+* ℂ} {hz : ∀ x : k, z (f (MvPolynomial.C x)) = σ x}
    {w : J → E} {c : TupleIndex O → F} {b : TupleIndex O → R}
    {s : Set E} {t : Set R} {Q : Formula c (tupleJet O F)}
    (d : OrderedTuple (p := p) (q := q) O σ hz w b s t Q)

set_option maxHeartbeats 400000 in
/-- Use the same affine parameter in the detector chart and the
continued desk mark. The first equality also specifies the path
needed for reading the room on the closed face. -/
theorem section_segment (hc : algebraMap F ℂ ∘ c = tupleCenter O)
    {H : Hall} (u : SectionPorts H O) (h : H.A →+* E)
    (a m : ∀ j, (O.t j).ι → E) (incl : tupleCoeffs O a m ⊆ s)
    (line : ∀ j i, b ⟨j, some i⟩ =
      p (Polynomial.C (a j i) + Polynomial.X * Polynomial.C (m j i)))
    (base : ∀ j i, a j i = h ((u.face j).ψ ((O.B j).face.X i)))
    (slope : ∀ j i, m j i = h (u.slope j i))
    {ε η : ℝ} (χ : (Fin g → ℂ) → d.M.A.R →+* ℂ)
    (cont : ∀ l, ContinuousOn (fun v => χ v l) (closedBall 0 ε))
    (fixed : ∀ v ∈ closedBall 0 ε,
      ((χ v).comp d.M.D.ev).comp (algebraMap d.hall.E d.hall.A) = algebraMap d.hall.E ℂ)
    (r : (Fin g → ℂ) → d.base.B →+* ℂ)
    (y : C(↥(closedBall (0 : Fin g → ℂ) η), H.Mark))
    (read : ∀ t, H.eval (y t) = (r t.val).comp (d.base.base.comp h))
    (agree : ∀ v ∈ closedBall 0 ε, v ∈ closedBall 0 η → χ v = (r v).comp d.M.A.incl)
    {v₀ v₁ : Fin g → ℂ} (h₀ : v₀ ∈ closedBall 0 ε) (h₁ : v₁ ∈ closedBall 0 ε)
    (e₀ : v₀ ∈ closedBall 0 η) (e₁ : v₁ ∈ closedBall 0 η) :
    ∃ (θ : Path ((χ v₀).comp d.M.D.ev) ((χ v₁).comp d.M.D.ev))
      (ψ : Path (y ⟨v₀, e₀⟩) (y ⟨v₁, e₁⟩)),
      (∀ t, θ t = (χ ((1 - (t : ℝ)) • v₀ + (t : ℝ) • v₁)).comp d.M.D.ev) ∧
      ∀ t, StationaryFor (O := O) (H := d.hall) (C := d.M.line) d.zero
        (θ t) (u.arcs (ψ t)) d.legs.arm := by
  refine desk_segment (D := H) (fun v => (χ v).comp d.M.D.ev)
    (fun i => cont (d.M.D.ev i)) y (fun x p₀ =>
      StationaryFor (O := O) (H := d.hall) (C := d.M.line) d.zero x (u.arcs p₀) d.legs.arm)
    ?_ h₀ h₁ e₀ e₁
  intro v hv he
  refine d.stationary_at hc (r v) (χ v) (agree v hv he) (fixed v hv)
    a m incl line (u.arcs (y ⟨v, he⟩)) ?_ ?_
  · intro j i
    rw [base, ← u.base_eval, read]
    rfl
  · intro j i
    rw [slope]
    exact RingHom.congr_fun (read ⟨v, he⟩).symm (u.slope j i)

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine.OrderedTuple
