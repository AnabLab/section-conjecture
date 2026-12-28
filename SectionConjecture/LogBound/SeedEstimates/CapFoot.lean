import SectionConjecture.LogBound.SeedEstimates.CapEvaluation
import SectionConjecture.LogBound.SeedEstimates.CuspLifts

/-!
# The prescribed endpoint has the same base as the column comparison

Restrict the evaluated marked section to the base functions. The shift
used to nominate the sheet fixes all these functions.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep

open OAI.AlgebraicGeometry.ZilberPink Tangent Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Grid
open Transport.PeriodCalibration Transport.Transit HodgeBounds
open DiagramBounds FourierGates VolumeComparison Puiseux ArchSlice
open TraceCharts MarkedCharts LocalSplitting Specialize
open scoped Alphabet

variable {R W : Type} [CommRing R] [CommRing W] {E : Edge R W}
    {C : Extension E} {b₀ b : R →+* ℂ} {u₀ u : W →+* ℂ} {a₀ a : Ray E.A}
    {φ : Transit.Move} {L : TensorBand} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    {w : ArchSlice.Wire L ℓ σ}

/-- The two bounds for the disk and the cusp clearance are independent
of the angles. The root order changes the winding alone. -/
theorem Source.AtAngles.radii {x θ : Circle} {s τ : ℂ} (h : Source.AtAngles ℓ x θ s τ) :
    ‖s‖ = Real.exp (-ℓ.S true) ∧ ‖Puiseux.q τ‖ = Real.exp (-ℓ.S false) := by
  refine ⟨by rw [h.1, norm_swirl], ?_⟩
  rw [h.2, ← HodgeMetric.norm_q_logRay, Puiseux.norm_q, Puiseux.norm_q,
    Complex.add_im, Complex.ofReal_im, add_zero]

variable [Current] [ConnectedSpace (PrimeSpectrum E.A)]
    {O : VariationTuple} {V : TensorPresentation O L.n} {l : w.Letters} {α : l.Program}
    {Z : Hall} {X : ArithmeticSystem 2 Z L.n} {integral : X.Integral}
    {tower : ArithmeticSystem.TorsorFrame integral} {n : ℕ} {h₀ : E.Runs a₀ b₀ u₀}

open MovingGates

/-- The evaluation on the cap identifies the base at the endpoint,
regardless of the initial shift or the vertical angle. -/
theorem Source.Evaluates.at_foot {d : Source C h₀ V tower n α}
    {x θ : Circle} {m : Sol u C.K} {h : E.Runs a b u}
    (ev : d.Evaluates h x θ m φ) (wet : w.Wet)
    (line : w.S.C.B →+* Z.A)
    (read : d.read.comp (algebraMap w.S.C.B w.M.F.A) =
      (algebraMap Z.A (tower.T n)).comp line) :
    ((u.comp d.map).comp line).comp (algebraMap w.S.A w.S.C.B) = Wire.foot wet x := by
  rw [← Wire.lift_base wet x θ 0]
  refine RingHom.ext fun f => ?_
  have a := ev.2 (Jet.origin w.S.C w.M.F f)
  rw [← d.initial_shift, Torsor.push_apply, Jet.origin, RingHom.comp_apply, AlgEquiv.commutes] at a
  have r := RingHom.congr_fun read (algebraMap w.S.A w.S.C.B f)
  have t := RingHom.congr_fun d.map_lift (line (algebraMap w.S.A w.S.C.B f))
  simp only [RingHom.comp_apply] at r t
  rw [r, t, m.commutes] at a
  exact a.symm

end SectionConjecture.LogBound.SeedEstimates.RootedSweep
