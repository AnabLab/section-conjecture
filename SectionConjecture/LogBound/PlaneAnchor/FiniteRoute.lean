import SectionConjecture.LogBound.PlaneAnchor.RouteColor
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.Degeneration
import OAI.NumberTheory.Transcendence.IteratedPeriods.Etale.LisseCohomology
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.MarkedSpreads

/-!
# Finite comparison tests on all arithmetic routes

Let `S` be a marked arithmetic base, `J` a marked base with a tangential boundary edge over `S`,
and `Z`, `D` cell families over them with lisse cohomology. This file proves C2.16 of the curve
construction planned on issue #2721 (steps 5 and 6 of the finite comparison): a comparison of
the degree one cohomology of the two families with coefficients in `ℤ/N`, given at every mark
of `S`, commutes with transport along every étale route of `S` as soon as it does so along
automorphisms of `ℂ` and along analytic paths.

* `finite_route`: the extension of both tests to all routes. The routes that satisfy the
  equation form a closed set, so `via_sail` reduces the claim to an automorphism followed by one
  analytic path. The intermediate point gets an arbitrary marking, shared by the two pieces.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Transport

open AlgebraicGeometry
open OAI.AlgebraicGeometry.ZilberPink FlagGeneration.CurveDetection
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems IteratedPeriods.Etale

/-- At any finite level the actual comparison can be checked on conjugations
and analytic paths. The intermediate marking may be chosen arbitrarily. -/
theorem finite_route [Tangent.Current] {S J : Hall} {E : Tangent.Edge S.A J.A}
    (a : ∀ s : S.Mark, MarkedRay J E (S.eval s))
    {Z : Cell (SchFT S.A)} {D : Cell (SchFT J.A)}
    (hZ : LisseCohomology Z) (hD : LisseCohomology D)
    (z : ∀ s, Z.Leg (S.port (S.loc s)))
    (d : ∀ s, D.Leg (J.port (J.loc ((a s).lift 1))))
    (N : ℕ) [NeZero N]
    (c : ∀ s, (z s).cell.Het (ZMod N) 1 → (d s).cell.Het (ZMod N) 1)
    (via : ∀ (s t : S.Mark) (σ : ℂ ≃ₐ[ℚ] ℂ)
      (h : ∀ b, σ (S.loc s b) = S.loc t b) x,
      let r := S.via (x := S.loc s) (y := S.loc t) σ.toAlgHom.toRingHom h
      hD.transportHet N 1 (d s) (d t) ((a s).up (a t) r) (c s x) =
        c t (hZ.transportHet N 1 (z s) (z t) r x))
    (sail : ∀ (s t : S.Mark) (p : Path.Homotopic.Quotient (S.loc s) (S.loc t)) x,
      hD.transportHet N 1 (d s) (d t) ((a s).up (a t) (S.sail p)) (c s x) =
        c t (hZ.transportHet N 1 (z s) (z t) (S.sail p) x)) :
    ∀ (s t : S.Mark) (r : S.Route (S.loc s) (S.loc t)) x,
      hD.transportHet N 1 (d s) (d t) ((a s).up (a t) r) (c s x) =
        c t (hZ.transportHet N 1 (z s) (z t) r x) := by
  intro s t
  refine via_sail S _ ?_ ?_
  · -- both sides depend locally constantly on the route, so the equation is a closed condition
    have hu : IsLocallyConstant fun r : S.Route (S.loc s) (S.loc t) =>
        hD.transportHet N 1 (d s) (d t) ((a s).up (a t) r) :=
      (hD.locallyConstant_transportHet N 1 (d s) (d t)).comp_continuous
        (E.continuous_up (a s).runs (a t).runs)
    have hl := hZ.locallyConstant_transportHet N 1 (z s) (z t)
    exact ⟨(hu.prodMk hl) {q | ∀ x, q.1 (c s x) = c t (q.2 x)}ᶜ⟩
  · intro w σ h p x
    obtain ⟨m, rfl⟩ := S.surjective w
    -- split both transports at `m`, with the same intermediate legs `z m` and `d m`
    let r := S.via (x := S.loc s) (y := S.loc m) σ.toAlgHom.toRingHom h
    have e : (a s).up (a t) (r.trans (S.sail p)) =
        ((a s).up (a m) r).trans ((a m).up (a t) (S.sail p)) :=
      E.up_trans (a s).runs (a m).runs (a t).runs r (S.sail p)
    calc hD.transportHet N 1 (d s) (d t) ((a s).up (a t) (r.trans (S.sail p))) (c s x)
        = hD.transportHet N 1 (d m) (d t) ((a m).up (a t) (S.sail p))
            (hD.transportHet N 1 (d s) (d m) ((a s).up (a m) r) (c s x)) := by
          rw [e, hD.transportHet_trans_apply N 1 (d s) (d m) (d t)]
      _ = hD.transportHet N 1 (d m) (d t) ((a m).up (a t) (S.sail p))
            (c m (hZ.transportHet N 1 (z s) (z m) r x)) := congrArg _ (via s m σ h x)
      _ = c t (hZ.transportHet N 1 (z m) (z t) (S.sail p)
            (hZ.transportHet N 1 (z s) (z m) r x)) := sail m t p _
      _ = c t (hZ.transportHet N 1 (z s) (z t) (r.trans (S.sail p)) x) :=
          congrArg (c t)
            (hZ.transportHet_trans_apply N 1 (z s) (z m) (z t) r (S.sail p) x).symm

end SectionConjecture.LogBound.PlaneAnchor.Transport
