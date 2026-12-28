import SectionConjecture.LogBound.SeedEstimates.CapTransport

/-!
# The arithmetic return and the passive displacement on the same sheet

Trmark 194–212 and 370–395. After following the opening ray, project
the tangential lift through the room chart. The opening ray cancels.
The prescribed field embedding acts on the original closed sheet,
then the passive segment and the stationary ray carry its image.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep.RoomCap

open OAI.AlgebraicGeometry.ZilberPink Tangent Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems EtalePathAction

variable {R W D : Type} [CommRing R] [CommRing W] [CommRing D]
    [Current] {E : Edge R W} {a b : Ray E.A} {u v : W →+* ℂ} {x y : R →+* ℂ}
    (i : D →+* E.A) (h : E.Runs a x u) (k : E.Runs b y v)

/-- Projecting to the room with its peg still present cancels exactly
the opening ray that starts the lifted path. -/
theorem project_opening {x₀ : D →+* ℂ} (at₀ : (x.comp E.base).comp i = x₀)
    (p : _root_.Path x₀ (u.comp (E.loc.comp i)))
    (hp : ∀ t, (h.path t).comp i = p t) (q : Tangent.Route x y) :
    (sail p).trans (send (E.loc.comp i) rfl rfl (E.up h k q)) =
      (send (E.base.comp i) at₀ rfl q).trans (sail (k.path.map (compC i).continuous)) := by
  rw [← send_send E.loc rfl rfl i rfl rfl, E.loc_up,
    send_trans i _ at₀, send_symm,
    send_sail i at₀ rfl h.path p hp, trans_symm_cancel,
    send_trans i _ rfl, send_send,
    send_sail i rfl rfl k.path (k.path.map (compC i).continuous) (fun _ => rfl)]
  rfl

/-- At the other end the marked solution is the continuation through
the specified image of the initial solution on the closed fibre. -/
theorem carried_sail [ConnectedSpace (PrimeSpectrum D)] {x₀ x₁ : D →+* ℂ} {z : R →+* ℂ}
    (at₀ : (x.comp E.base).comp i = x₀)
    (at₁ : (z.comp E.base).comp i = x₁)
    (p : _root_.Path x₀ (u.comp (E.loc.comp i)))
    (hp : ∀ t, (h.path t).comp i = p t)
    (φ : ℂ →+* ℂ) (base : φ.comp x = z)
    (θ : _root_.Path z y) (l : _root_.Path x₁ ((y.comp E.base).comp i))
    (hl : ∀ t, (θ t).comp (E.base.comp i) = l t)
    {U : Type} [CommRing U] [Algebra D U] [Algebra.Etale D U] [Module.Finite D U]
    (s : Sol x₀ U) (s' : Sol x₁ U) (pin : φ.comp s.toRingHom = s'.toRingHom) :
    sol (send (E.loc.comp i) rfl rfl (E.up h k ((via φ base).trans (sail θ))))
      (sol (sail p) s) =
        sol (sail (l.trans (k.path.map (compC i).continuous))) s' := by
  have eq := project_opening i h k at₀ p hp ((via φ base).trans (sail θ))
  have hx : φ.comp x₀ = x₁ := by
    rw [← at₀, ← RingHom.comp_assoc, ← RingHom.comp_assoc, base, at₁]
  have result : sol (via φ hx) s = s' :=
    Sol.ext fun a => RingHom.congr_fun ((sol_field (carrier φ hx) s).trans pin) a
  have segment : send (E.base.comp i) at₀ rfl ((via φ base).trans (sail θ)) =
      (via φ hx).trans (sail l) := by
    rw [send_trans (E.base.comp i) _ at₁, send_via,
      send_sail (E.base.comp i) at₁ rfl θ l hl]
  rw [segment, Site.FPath.trans_assoc] at eq
  let final := k.path.map (compC i).continuous
  have along := congrArg (fun g => sol g s) eq
  have begin_eq := congrArg (fun e => e s)
    (sol_trans (A := U) (sail p) (send (E.loc.comp i) rfl rfl
      (E.up h k ((via φ base).trans (sail θ)))))
  have finish_eq := congrArg (fun e => e s)
    (sol_trans (A := U) (via φ hx) ((sail l).trans (sail final)))
  refine begin_eq.symm.trans (along.trans (finish_eq.trans ?_))
  exact (congrArg (sol ((sail l).trans (sail final))) result).trans
    (congrArg (fun g => sol g s') (sail_trans l final).symm)

end SectionConjecture.LogBound.SeedEstimates.RootedSweep.RoomCap
