module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.Gate.Continuity
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.Frame
import OAI.AlgebraicGeometry.ZilberPink.Transport.LocalStep.Convergence
import all OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights.Counter

/-!
# Evaluating marked charts on analytic arcs in the pool

Arithmetic estimates K.3.3 and Proof-SeedSquare §4. An individual
price on each function of the torsor suffices to evaluate the
whole marking at every interior point, and to vary it analytically.
The estimates apply to any bottom chart.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace SectionConjecture.LogBound.MovingGates

open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds VolumeComparison
open OAI.AlgebraicGeometry.ZilberPink.Transport Adapter Port
open Puiseux PuiseuxBounds Arith CompositeHeights MarkedSystems Filter
open scoped Topology

variable {P : Pool} {R : Type} [CommRing R] {σ : qbar →+* ℂ} {x : Place}

/-- Per-function bounds throughout the two-variable domain.
The pole order and offset may depend on the function. -/
def Priced (P : Pool) (p : R →+* PuiseuxField) : Prop :=
  ∀ y, ∃ f : Fare, Tag P.w P.e f (box (p y))

namespace Priced

variable {p : R →+* PuiseuxField} (h : Priced P p)
include h

/-- Interior values and derivatives on all the marked coordinates. -/
theorem interior (hx : P.Wet σ x) (y : R) :
    Absolute σ x (p y) ∧ DifferentiableAt ℂ (fun a => eval σ a (p y)) x := by
  obtain ⟨_, f⟩ := h y
  specialize f (Emb.ofCompleted none σ)
  rw [Emb.cHom_ofCompleted] at f
  obtain ⟨ha, hd, -⟩ := glow f hx.sx hx.nz hx.uz
  rw [show fuse (x true) (x false) = x from funext (by rintro (_|_) <;> rfl)] at ha hd
  exact ⟨ha () (), hd () ()⟩

/-- The ring-valued marking evaluated on the given analytic arc. -/
theorem track {γ : ℂ → Place} (an : AnalyticAt ℂ γ 0) (wet : P.Wet σ (γ 0)) :
    ∃ a : ℂ → R →+* ℂ, (∀ᶠ z in 𝓝 0, ∀ y, AnalyticAt ℂ (fun t => a t y) z) ∧
      ∀ᶠ z in 𝓝 0, ∀ y, a z y = eval σ (γ z) (p y) := by
  classical
  let m (z : ℂ) (hz : P.Wet σ (γ z)) : R →+* ℂ :=
    (evalRingHom σ (γ z)).comp (p.codRestrict _ (fun y => (h.interior hz y).1))
  let a (z : ℂ) := if hz : P.Wet σ (γ z) then m z hz else m 0 wet
  have eq : ∀ᶠ z in 𝓝 0, ∀ y, a z y = eval σ (γ z) (p y) := by
    filter_upwards [an.continuousAt.eventually (LocalStep.wet_nbhd wet)] with z hz y
    rw [show a z = m z hz from dite_eq_left hz]
    rfl
  have hd : ∀ᶠ z in 𝓝 0, ∀ y, DifferentiableAt ℂ (fun t => eval σ (γ t) (p y)) z := by
    filter_upwards [Complex.analyticAt_iff_eventually_differentiableAt.mp an,
      an.continuousAt.eventually (LocalStep.wet_nbhd wet)] with z az hz y
    exact (h.interior hz y).2.comp z az
  refine ⟨a, ?_, eq⟩
  filter_upwards [eventually_eventually_nhds.mpr hd,
    eventually_eventually_nhds.mpr eq] with z hz he y
  exact (Complex.analyticAt_iff_eventually_differentiableAt.mpr
    (hz.mono fun _ u => u y)).congr (he.mono fun _ u => (u y).symm)

end Priced
end SectionConjecture.LogBound.MovingGates
