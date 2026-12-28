import SectionConjecture.LogBound.SeedEstimates.IssuedReturn

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep

open OAI.AlgebraicGeometry.ZilberPink Tangent Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems

variable {R W : Type} [CommRing R] [CommRing W] {E : Edge R W}
    [Current] [ConnectedSpace (PrimeSpectrum E.A)] [ConnectedSpace (PrimeSpectrum W)]
    {b : R →+* ℂ} {u₀ u : W →+* ℂ} {a₀ a : Ray E.A}

open EtalePathAction

/-- On a cover of the closed chart the rooted change of ray carries
the restriction of a sheet from the same face point on the two rays. -/
theorem restrict_change_of_ray
    (h₀ : E.Runs a₀ b u₀) (h : E.Runs a b u)
    {D J : Type} [CommRing D] [CommRing J] [ConnectedSpace (PrimeSpectrum D)]
    [Algebra D J] [Algebra.Etale D J] [Module.Finite D J]
    {K : Type} [CommRing K] [Algebra W K] [Algebra.Etale W K] [Module.Finite W K]
    (i : D →+* E.A) (g : J →+* K)
    (comm : g.comp (algebraMap D J) = (algebraMap W K).comp (E.loc.comp i))
    (v : Sol ((b.comp E.base).comp i) J) (m : Sol u₀ K)
    (first : (sol (sail (h₀.path.map (compC i).continuous)) v).toRingHom =
      m.toRingHom.comp g) :
    (sol (sail (h.path.map (compC i).continuous)) v).toRingHom =
      (sol (E.up h₀ h (.refl _)) m).toRingHom.comp g := by
  have eq := EtalePathAction.natural (E.loc.comp i) (Tangent.seat _ rfl) (Tangent.seat _ rfl)
    g comm (E.up h₀ h (.refl _)) (sol (sail (h₀.path.map (compC i).continuous)) v) m first
  have path : (send (E.loc.comp i) rfl rfl (E.up h₀ h (.refl _)) :
      Route (u₀.comp (E.loc.comp i)) (u.comp (E.loc.comp i))) =
      (sail (h₀.path.map (compC i).continuous)).symm.trans
        (sail (h.path.map (compC i).continuous)) := by
    refine (send_send E.loc rfl rfl i rfl rfl _).symm.trans ?_
    rw [E.loc_up, send_refl, Site.FPath.refl_trans, send_trans (y := b.comp E.base) i rfl rfl rfl,
      send_symm, send_sail i rfl rfl h₀.path (h₀.path.map (compC i).continuous) (fun _ => rfl),
      send_sail i rfl rfl h.path (h.path.map (compC i).continuous) (fun _ => rfl)]
    rfl
  have back {x y z : D →+* ℂ} (p : Route x y) (q : Route x z) (s : Sol x J) :
      sol (p.symm.trans q) (sol p s) = sol q s := by
    rw [← Equiv.trans_apply, ← EtalePathAction.sol_trans, trans_symm_cancel]
  refine Eq.trans ?_ eq
  change _ = (sol (send (E.loc.comp i) rfl rfl (E.up h₀ h (.refl _))) _).toRingHom
  rw [path]
  exact congrArg Sol.toRingHom (back _ _ v).symm

end SectionConjecture.LogBound.SeedEstimates.RootedSweep
