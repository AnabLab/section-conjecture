import SectionConjecture.LogBound.GeneratingLine.TargetPair
import SectionConjecture.LogBound.SeedEstimates.GradeHit
import SectionConjecture.LogBound.SeedEstimates.WindowGrade

/-!
# Both arms and both lifted rays at a window grade

Trwindow 92–116 and trmark 122–220. Use the embedding return of the
displaced grade itself. The reads on the ordered lift and the analytic
hits below have the very same two arcs, based at its target.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.M5

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection Transport
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems Matrix
open Period HodgeBounds.DiagramBounds HodgeBounds.FourierGates Polynomial
open Displaced ArchSlice.Wire.Letters GeneratingLine RootedSweep
open scoped Classical

variable [Tangent.Current] {X : SystemData} {n : FI} {Y : Availability.HodgeEstimate n}
    {H : Hall} (w : DetectorData X Y) (f : Pass H X.X.H) (a : Y.ι) (c : H.A)
    (ℓ : PrescribedBranch ℂ) (p : EmbeddingReturn H)

/-- The chart requires a nonempty fibre. The detector already
supplies a nonzero monodromy operator on it. -/
theorem grade_nonempty {m d k : ℕ} {s : X.X.H.Mark}
    (h : w.SatisfiesBounds m d k s) : Nonempty n := by
  let _ := w.dec
  by_contra! empty
  exact h.boundedDetector.finds.nonzero (Matrix.ext fun i _ => isEmptyElim i)

local notation "g" => grade w f a c ℓ p
local notation "z₀" => Pass.lift (w.j.comp f) p.y
local notation "l₀" => p.φ ∘ Grade.left (g)
local notation "r₀" => p.φ ∘ Grade.right (g)
local notation "a₁" => Y.b.arc (z₀) (l₀)
local notation "a₂" => Y.b.arc (z₀) (r₀)

section Algebraic

variable {E R : Type} [CommRing E] [CommRing R] (i : H.A →+* E)
    {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {r : ℕ}
    {u : MvPolynomial (Fin r) k →+* E} {q : R →+* E} {z : E →+* ℂ}
    {J : Type} {L : IntermediateField ℚ ℂ}
    {σ : k →+* ℂ} {hz : ∀ x : k, z (u (MvPolynomial.C x)) = σ x}
    {t : J → E} {e v : Option Y.ι ⊕ Option Y.ι → L}
    {s : Set E} {s' : Set R} {Q : Formula e v} {j : E[X] →+* R}
    (d : OrderedPair (p := j) (q := q) Y.B σ hz t
      (detectorPair (w.j.comp f) i a c j) s s' Q)

theorem grade_arms (incl : detectorCoeffs (w.j.comp f) i c ⊆ s)
    (x : d.base.B →+* ℂ) (χ : d.M.A.R →+* ℂ)
    (lift : x.comp d.M.A.incl = χ) (read : H.eval p.y = x.comp (d.base.base.comp i)) :
    ReadsArms (F := Y.flower) (a₁) (a₂) d.u χ :=
  target_arms (w.j.comp f) i a c j d p.y _ _ incl x χ lift read
    (grade_left w f a c ℓ p) (grade_right w f a c ℓ p)

end Algebraic

local notation "g₀" => Grade.mk Y
  (EmbeddingReturn.mk (z₀) (z₀) (RingHom.id ℂ) rfl)
  (l₀) (r₀) (fun _ => phase ℓ) (fun _ => turn ℓ)
local notation "atSpin" => (fun (v : Grade n) z =>
  Grade.mark v (swirl (ℓ.S true) z) (rootAngle ℓ z))

set_option maxHeartbeats 400000 in
theorem grade_hits {m N : ℕ} (good : Y.flower.Ready m)
    (fits : (g).Fits N (ℓ.S true) (rootAngle ℓ))
    (change : ∀ {s₀ : ℂ} {α₀ : ℝ}, ((g).mark s₀ α₀).Regular →
      ((g₀).mark s₀ α₀).Regular →
      ∃ d : GL (n × n) ℤ_[2], ∀ (s : ℂ) (α : ℝ), ((g₀).mark s α).Regular →
        (g).mark s α = placed d ((g₀).mark s α)) :
    ∃ d : GL (n × n) ℤ_[2],
      (∀ z, atSpin (g) z = placed d (atSpin (g₀) z)) ∧
      (∀ z, (atSpin (g) z).B.L < N) ∧
      ∀ x θ, ∃ s τ, Source.AtAngles ℓ x θ s τ ∧
        ((good.side (a₁)).tensor (good.side (a₂)).dual).Hit (RingHom.id ℂ) s τ
          (atSpin (g₀) (pair x θ)) :=
  fits.at_target good (fun _ => phase_turn ℓ) change

end SectionConjecture.LogBound.SeedEstimates.M5
