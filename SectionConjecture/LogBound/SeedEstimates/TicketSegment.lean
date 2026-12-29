import SectionConjecture.LogBound.SeedEstimates.PassiveDisk
import SectionConjecture.LogBound.SeedEstimates.RoomSegment

/-!
# The prescribed ticket on the passive desk segment

Trmark 194–212 and 370–395. The same line path that transports
the stationary mark lifts in the room of the issued closed sheet.
Its interior estimate applies to that sheet before any new ray.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep

open OAI.AlgebraicGeometry.ZilberPink Tangent Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Grid
open Transport.PeriodCalibration HodgeBounds FourierGates VolumeComparison Puiseux ArchSlice
open TraceCharts PuiseuxBounds MarkedCharts LocalSplitting Specialize RoomCap Polynomial Metric
open scoped Alphabet

variable {L : TensorBand} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    (w : ArchSlice.Wire L ℓ σ)
    {H : Hall} {R : Type} [CommRing R] [Algebra R[X] H.A] {ev : H.A →+* R}

/-- Lift the actual affine path retained by the desk. No identification
of rooms across the two stationary rays is required. -/
theorem ticket_segment (room : w.Room) (u : Spin)
    (face : w.S.A →+* H.A) (hev : ev.comp (algebraMap R[X] H.A) = evalRingHom 0)
    (axis : face (w.U.u 0) = algebraMap R[X] H.A X)
    (p : Fin w.U.g → R)
    (pass : ∀ i : Fin w.U.g, face (w.U.u i.succ) = algebraMap R[X] H.A (Polynomial.C (p i)))
    (x : (Fin w.U.g → ℂ) → R →+* ℂ) (b : Fin w.U.g → ℂ) {ε : ℝ}
    (cont : ∀ a, ContinuousOn (fun z => x z a) (closedBall 0 ε))
    (coords : ∀ z ∈ closedBall 0 ε, ∀ i, x z (p i) = b i + z i)
    {z₀ z₁ : Fin w.U.g → ℂ} (zero : z₀ ∈ closedBall 0 ε) (one : z₁ ∈ closedBall 0 ε)
    (start : ((x z₀).comp ev).comp face = σ.comp w.M.q)
    (move : ∀ i : Fin w.U.g, z₁ i = z₀ i + subPt w.s σ (w.palette u) (some i.succ))
    (θ : _root_.Path ((x z₀).comp ev) ((x z₁).comp ev))
    (leg : ∀ t, θ t = (x ((1 - (t : ℝ)) • z₀ + (t : ℝ) • z₁)).comp ev)
    (r : Room w.S.c w.M.F w.M.e) (hc : w.S.c ∈ w.S.C.holes)
    (δ : r.E →+* qbar) (hδ : r.Over w.M.q δ)
    {B : Type} [CommRing B] (j : r.D →+* B) (b₁ : B →+* ℂ)
    (finish : (b₁.comp j).comp (algebraMap (Polynomial w.S.A) r.D) =
      eval₂RingHom (((x z₁).comp ev).comp face) 0) :
    w.M.q (w.U.u 0) = 0 ∧
    ∃ l : _root_.Path ((σ.comp δ).comp (algebraMap r.D r.E)) (b₁.comp j),
      (∀ t, (l t).comp (algebraMap (Polynomial w.S.A) r.D) =
        eval₂RingHom ((θ t).comp face) 0) ∧
      ∀ (M : w.M.RoomLift w.U), FullRoom M.r → Reads M.r →
      ∀ shift : w.M.G, w.M.F.push shift (w.γ 0).1 = M.marking →
      ∀ t, Inside (w := w) M (displacement w
        ((l t).comp (algebraMap (Polynomial w.S.A) r.D))) := by
  obtain ⟨origin, _, cont', start', finish', inside⟩ :=
    passive_segment w room u face hev axis p pass x b cont coords zero one start move
  obtain ⟨l, hl⟩ := room_segment (w := w) r hc δ hδ j b₁ _ cont' start'
    (finish.trans (congrArg (fun m => eval₂RingHom m 0) finish'.symm))
  refine ⟨origin, l, fun t => ?_, fun M whole reads shift h t => ?_⟩
  · rw [leg]
    exact hl t
  · rw [hl]
    exact inside M whole reads shift h t

end SectionConjecture.LogBound.SeedEstimates.RootedSweep
