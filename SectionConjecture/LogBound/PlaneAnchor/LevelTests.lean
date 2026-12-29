import OAI.AlgebraicGeometry.ZilberPink.Period.System

/-!
# Finite tests for level-four transport

This file proves that finitely many finite étale tests chosen before pullback force level-four
transport on the pullback. This is C2.20 of the C2 curve construction for issue #2721.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Transport

open AlgebraicGeometry
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink
open scoped Matrix.Norms.Elementwise

/-- A fixed finite list of local systems before the choice of the cover.
The hypothesis after pullback is tested at one marked basepoint. -/
theorem finite_level_tests {J : Hall} [PathConnectedSpace J.Mark]
    {n : Type} [Fintype n] [DecidableEq n] (V : ArithmeticSystem 2 J n) :
    ∃ T : Finset (Site.FTest (EtSite (Sp J.A))),
    ∀ (H : Hall) [PathConnectedSpace H.Mark] (f : Pass H J) (s : H.Mark),
      (∀ (r : H.Route (H.loc s) (H.loc s)) (t), t ∈ T →
        (f.sendLift s s r).test t = Equiv.refl _) →
      Period.LevelFour (V.pull f) := by
  classical
  let U : Set (J.Route (J.loc J.zero) (J.loc J.zero)) :=
    {r | ‖(V.tr J.zero J.zero r).val - 1‖ < (1 / 4 : ℝ)}
  have hc : Continuous (fun r : J.Route (J.loc J.zero) (J.loc J.zero) ↦
      ‖(V.tr J.zero J.zero r).val - 1‖) :=
    ((Units.continuous_val.comp (V.continuous_tr _ _)).sub continuous_const).norm
  have hU : U ∈ nhds (Site.FPath.refl (J.port (J.loc J.zero))) := by
    apply (isOpen_lt hc continuous_const).mem_nhds
    simp [V.tr_refl]
  obtain ⟨t, v, ht⟩ := Site.FPath.nhds_basis (Site.FPath.refl _) hU
  refine ⟨{t}, ?_⟩
  intro H _ f s hs
  have hloop (r : H.Route (H.loc s) (H.loc s)) :
      ‖((V.pull f).tr s s r).val - 1‖ ≤ (1 / 4 : ℝ) := by
    let p := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath J.zero (f.lift s))
    let a := J.sail (p.map J.loc)
    let q := f.sendLift s s r
    have hq : q.test t = Equiv.refl _ := hs r t (Finset.mem_singleton_self t)
    have he : ((a.trans q).trans a.symm).test t = Equiv.refl _ := by
      simp [Site.FPath.trans, Site.FPath.symm, hq]
    have hb := ht ((a.trans q).trans a.symm) (by
      simp only [Site.FPath.tr_test, he, Site.FPath.refl])
    change ‖(V.tr J.zero J.zero ((a.trans q).trans a.symm)).val - 1‖ < _ at hb
    have ha : V.tr J.zero (f.lift s) a = 1 := V.tr_sail _ _ p
    simpa only [V.tr_trans, V.tr_symm, ha, inv_one, mul_one, one_mul,
      ArithmeticSystem.pull_tr] using hb.le
  intro u w r
  let p := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath s u)
  let q := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath w s)
  have hb := hloop (((H.sail (p.map H.loc)).trans r).trans (H.sail (q.map H.loc)))
  simpa only [(V.pull f).tr_trans, (V.pull f).tr_sail, mul_one, one_mul] using hb

end SectionConjecture.LogBound.PlaneAnchor.Transport
