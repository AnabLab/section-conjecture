import SectionConjecture.LogBound.InternalSheets.ObservationDisk
import SectionConjecture.LogBound.TraceCharts.SlotRay

/-!
# Fitted free slots on the observation ray

Trmean 316–323. Match the free roots of the moving gate to the palette
of the actual observation. The independent arguments then trace the
whole common displacement, with each slot raised to its own order.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.InternalSheets.CommonAxes

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux
open OAI.Analysis.Harmonic PriceRows RowLaws SignedSamples TraceRows
open TraceCharts MovingGates
open scoped OAI.Analysis.Harmonic

attribute [local instance] MarkedRows.fintype MarkedRows.field MarkedRows.number

variable {κ : ℝ} {hk : 2 ≤ κ} {b j n g : ℕ} {q : ℝ} {c : Parameters} {A : Type}
  {m : A → MarkedRows hk b j n q (c.ordinary + c.privateDim)} {K : ℝ}
  (p : CommonAxes m g K) (o : p.slots.Outer b) (t : UnitAddTorus (Fin g)) (a : A)
  {J : Type} [Fintype J] (d : Axes J) (ψ : J ↪ (m a).L)
  {e : J → ℕ+} (he : (m a).e ∘ ψ = e)

local notation "phases" => Prod.snd (palette (m a) (p.slots.recover b (o, a, t)))

include he

/-- The fitted depth and phase on ordinary slots suffice for the
initial ray of the gate. No fit of the two sampled phases is needed. -/
theorem tint_free {S : J → ℝ} {θ : J → Circle}
    (hS : ∀ j ∈ d.free, S j = (m a).S (ψ j)) (hθ : ∀ j ∈ d.free, θ j = phases (ψ j)) :
    ∀ j ∈ d.free, tint e S θ j = tint (m a).e (m a).S phases (ψ j) := by
  intro j hj
  simp only [Puiseux.tint, Puiseux.rad, ← he, Function.comp_apply, hS j hj, hθ j hj]

/-- After fitting the independent arguments, their evaluation along
any matching free roots agrees with the observed ray for every complex
parameter. The axis map includes the ground coordinate permutation. -/
theorem eval_ray (axis : Fin g → J) (hd : ∀ i, axis i ∈ d.free)
    (haxis : ∀ i, ψ (axis i) = p.axis a i)
    (x : J → ℂ) (hx : ∀ j ∈ d.free, x j = tint (m a).e (m a).S phases (ψ j))
    (τ : qbar →+* ℂ) :
    (fun (z : ℂ) i => eval τ (z • x) (Axes.power e (axis i))) = p.ray o t a := by
  funext z i
  rw [power_ray, hx _ (hd i), ← he, Function.comp_apply, haxis i]
  rfl

end SectionConjecture.LogBound.InternalSheets.CommonAxes
