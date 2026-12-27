import SectionConjecture.LogBound.SeedEstimates.GenericDesk
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.CompatibleMapsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.SpreadDescent.GenericPaths

/-!
# A marked fraction-field desk for the joint detector open

For #2721, trperiod 1129–1155. Choose a generic mark of the level cover.
Use its actual lift through the localization, retaining the evaluation
on all coefficients of the cover.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedBridge

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open SeedEstimates.CircleSeed.GeometricTree.Ordinary

attribute [local instance] GeometricPeriods.Tin.holds

/-- The prescribed generic mark survives localization. The same pass
inverts the denominator and evaluates the coefficients at this mark. -/
theorem detector_sample {J : Hall} (b : J.A) (hb : b ≠ 0) (x : J.Mark)
    (hx : Function.Injective (J.loc x)) :
    ∃ (K : IntermediateField ℚ ℂ) (D : Desk K),
      (letI := D.val.toAlgebra; IsFractionRing D.A K) ∧
      ∃ g : Pass D J, g.Inlet b ∧ IsUnit (g.ψ b) ∧ g.lift D.zero = x ∧
        ∀ r, (D.val (g.ψ r) : ℂ) = J.loc x r := by
  obtain ⟨T, g, open_b, mark⟩ := Pass.inlet_mark x b ((map_ne_zero_iff _ hx).mpr hb)
  have inj : Function.Injective T.a.toRingHom := by
    let := g.ψ.toAlgebra
    have := open_b.away
    have eq (a : J.A) : T.a.toRingHom (algebraMap J.A T.A a) = J.loc x a := by
      change T.a (g.ψ a) = J.loc x a
      rw [← mark, Pass.loc_lift, T.loc_zero, Hom.pt_apply]
    refine (IsLocalization.injective_iff_map_algebraMap_eq
      (Submonoid.powers b) T.a.toRingHom).mpr fun a c => ?_
    rw [eq, eq, hx.eq_iff]
    exact open_b.principal.injective.eq_iff
  obtain ⟨K, D, e, frac⟩ := principal.of_generic T inj
  have chosen : ∃ f : Pass D.toHall J, f.Inlet b ∧ f.lift D.toHall.zero = x := by
    rw [e]
    exact ⟨g, open_b, mark⟩
  obtain ⟨f, hf, h⟩ := chosen
  refine ⟨K, D, frac, f, hf, hf.unit, h, fun r => ?_⟩
  rw [D.eq, ← h, Pass.loc_lift, Hall.loc_zero, Hom.pt_apply]

end

end SectionConjecture.LogBound.SeedBridge
