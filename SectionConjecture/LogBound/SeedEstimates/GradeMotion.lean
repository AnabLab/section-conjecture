import SectionConjecture.LogBound.GeneratingLine.MotionArms
import SectionConjecture.LogBound.GeneratingLine.OrderedWindow
import SectionConjecture.LogBound.GeneratingLine.PairedModel
import SectionConjecture.LogBound.SeedEstimates.DetectorGrade

/-!
# The two sampled slopes on a common motion

Trwindow 92–116 and trmark 122–220. The detector has its own chart
radius, while the motion on the original spread is chosen for the
whole window. Use a single displacement in their intersection.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.M5

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection Transport
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems Matrix
open Period HodgeBounds.DiagramBounds HodgeBounds.FourierGates Polynomial
open Displaced ArchSlice.Wire.Letters GeneratingLine RootedSweep
open scoped Classical
open Metric

variable [Tangent.Current] {X : SystemData} {n : FI} {Y : Availability.HodgeEstimate n}
    {H : Hall} (w : DetectorData X Y) (f : Pass H X.X.H) (a : Y.ι) (c : H.A)
    (ℓ : PrescribedBranch ℂ) (p : EmbeddingReturn H)

local notation "g" => grade w f a c ℓ p
local notation "z₀" => Pass.lift (w.j.comp f) p.y
local notation "l₀" => p.φ ∘ Grade.left (g)
local notation "r₀" => p.φ ∘ Grade.right (g)
local notation "a₁" => Y.b.arc (z₀) (l₀)
local notation "a₂" => Y.b.arc (z₀) (r₀)

variable {E R : Type} [CommRing E] [CommRing R] (i : H.A →+* E)
    {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {r : ℕ}
    {u : MvPolynomial (Fin r) k →+* E} {q : R →+* E} {z : E →+* ℂ}
    {J : Type} {L : IntermediateField ℚ ℂ}
    {σ : k →+* ℂ} {hz : ∀ x : k, z (u (MvPolynomial.C x)) = σ x}
    {t : J → E} {e v : Option Y.ι ⊕ Option Y.ι → L}
    {s : Set E} {s' : Set R} {Q : Formula e v} {j : E[X] →+* R}
    (d : OrderedPair (p := j) (q := q) Y.B σ hz t
      (detectorPair (w.j.comp f) i a c j) s s' Q)

theorem moving_grade_arms (incl : detectorCoeffs (w.j.comp f) i c ⊆ s) (hu : u.Etale)
    (χ : (Fin r → ℂ) → d.M.A.R →+* ℂ) {ε : ℝ}
    (anchor : χ 0 = d.base.point.comp d.M.A.incl)
    (cont : ∀ b, ContinuousOn (fun t => χ t b) (closedBall 0 ε))
    (coords : ∀ t ∈ closedBall 0 ε, ∀ j,
      χ t (d.M.A.chart (MvPolynomial.X j)) = z (u (MvPolynomial.X j)) + t j)
    (b : (Fin r → ℂ) → E →+* ℂ) {η : ℝ}
    (ref : b 0 = z) (scalars : ∀ t a, b t (u (MvPolynomial.C a)) = σ a)
    (move : ∀ t ∈ closedBall 0 η, ∀ j, b t (u (MvPolynomial.X j)) = z (u (MvPolynomial.X j)) + t j)
    (cu : ∀ e, ContinuousOn (fun t => b t e) (closedBall 0 η))
    (v₀ : Fin r → ℂ) (hχ : v₀ ∈ closedBall 0 ε) (hb : v₀ ∈ closedBall 0 η)
    (read : H.eval p.y = (b v₀).comp i) :
    ReadsArms (F := Y.flower) (a₁) (a₂) d.u (χ v₀) :=
  arms_on_ball (w.j.comp f) i a c j d incl hu χ anchor cont coords b ref scalars move cu
    v₀ hχ hb p.y read _ _ (grade_left w f a c ℓ p) (grade_right w f a c ℓ p)

open MarkedCharts

variable {Q₀ : Formula e (pairedNormal L Y.ι)}
    (D : OrderedPair (p := j) (q := q) Y.B σ hz t
      (detectorPair (w.j.comp f) i a c j) s s' Q₀)

set_option maxHeartbeats 400000 in
/-- Choose the radii on the ordered detector before the displacement,
the return, the root order and both sampled angles. -/
theorem grade_window (incl : detectorCoeffs (w.j.comp f) i c ⊆ s) (hu : u.Etale)
    (b : (Fin r → ℂ) → E →+* ℂ) {η : ℝ}
    (ref : b 0 = z) (scalars : ∀ t a, b t (u (MvPolynomial.C a)) = σ a)
    (move : ∀ t ∈ closedBall 0 η, ∀ j, b t (u (MvPolynomial.X j)) = z (u (MvPolynomial.X j)) + t j)
    (cu : ∀ e, ContinuousOn (fun t => b t e) (closedBall 0 η)) :
    letI : Algebra D.M.A.R[X] D.hall.A := D.M.D.param
    ∃ (K : Set (Option Y.ι ⊕ Option Y.ι → ℂ)) (χ : (Fin r → ℂ) → D.M.A.R →+* ℂ)
      (ε δ ρ : ℝ), 0 < ε ∧ 0 < δ ∧ 0 < ρ ∧ χ 0 = D.base.point.comp D.M.A.incl ∧
      (∀ a, ContinuousOn (fun t => χ t a) (closedBall 0 ε)) ∧
      (∀ t ∈ closedBall 0 ε, ∀ j,
        χ t (D.M.A.chart (MvPolynomial.X j)) = z (u (MvPolynomial.X j)) + t j) ∧
      ∀ v₀ ∈ closedBall 0 ε, v₀ ∈ closedBall 0 η →
        ((χ v₀).comp D.M.D.ev).comp (algebraMap D.hall.E D.hall.A) = algebraMap D.hall.E ℂ ∧
        Nonempty (CuspLine.DiskLift (J := D.hall) D.M.D.ev D.M.line D.u (χ v₀) K δ) ∧
        ∀ (p : EmbeddingReturn H), H.eval p.y = (b v₀).comp i → ∀ ℓ : PrescribedBranch ℂ,
          let g' := grade w f a c ℓ p
          let l := Y.b.arc g'.p.y (g'.p.φ ∘ g'.left)
          let r' := Y.b.arc g'.p.y (g'.p.φ ∘ g'.right)
          ReadsArms (F := Y.flower) l r' D.u (χ v₀) ∧
            Nonempty (DiskArms (J := D.hall) (F := Y.flower) l r' D.legs D.zero
              D.M.D.ev K ρ δ ℓ.d) := by
  let : Algebra D.M.A.R[X] D.hall.A := D.M.D.param
  obtain ⟨l⟩ := (inferInstance : Nonempty (Arc Y.B))
  obtain ⟨K, χ, ε, δ, ρ, he, hd, hr, anchor, cont, coords, arms⟩ :=
    OrderedPair.window_all (F := Y.flower) l l D rfl rfl (fun _ => rfl) (fun _ => rfl)
  have read := fun t h => (coords t h).1
  refine ⟨K, χ, ε, δ, ρ, he, hd, hr, anchor, cont, read, ?_⟩
  intro v₀ hχ hb
  refine ⟨(coords v₀ hχ).2.1, (coords v₀ hχ).2.2, ?_⟩
  intro ret eq br
  exact ⟨moving_grade_arms w f a c br ret i D incl hu χ anchor cont read b ref scalars move cu
    v₀ hχ hb eq, arms _ _ _⟩

end SectionConjecture.LogBound.SeedEstimates.M5
