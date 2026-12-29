import SectionConjecture.LogBound.PlaneAnchor.LevelFamily
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.Pullback

/-!
# A common level-four cover in the prescribed panel frames

A single change of base supplies level four for every generator. The
weights and Hodge grades in the hypotheses of the seed bridge stay fixed.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Transport

open AlgebraicGeometry
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems FlagInterpolation
open OAI.AlgebraicGeometry.ZilberPink
open Topology

/-- Pull a finite family of sound panels of moderate growth to a single
pointed finite étale cover, retaining both filtrations in the given frames. -/
theorem good_family {J : Hall} {ι : Type*} [Finite ι] {n : ι → Groups.FI}
    (V : ∀ i, Panel 2 J (n i)) (hv : ∀ i, (V i).Sound)
    (hp : ∀ i, Coefficients.Moderate (V i).P) (w d : ∀ i, n i → ℤ)
    (W : ∀ i s p, ((V i).fiber s).W p = std (-(w i)) (-p))
    (F : ∀ i s, ((V i).fiber s).F = push ((V i).P s).val (std (d i)))
    (tests : ∀ i, ∃ T : Finset (Site.FTest (EtSite (Sp J.A))),
      ∀ (H : Hall) [PathConnectedSpace H.Mark] (f : Pass H J) (s : H.Mark),
        (∀ (r : H.Route (H.loc s) (H.loc s)) (t), t ∈ T →
          (f.sendLift s s r).test t = Equiv.refl _) →
        Period.LevelFour ((V i).toArithmeticSystem.pull f))
    (cover : ∀ U : Set (J.Route J.a J.a), U ∈ 𝓝 (.refl _) →
      ∃ (H : Hall) (f : Pass H J), f.Pointed ∧ f.ψ.Finite ∧ f.ψ.Etale ∧
        ∃ e : f.pt H.a = J.a, ∀ r : H.Route H.a H.a, f.send e e r ∈ U) :
    ∃ (H : Hall) (f : Pass H J), f.Pointed ∧ f.ψ.Finite ∧ f.ψ.Etale ∧
      ∀ i, ((V i).pull f).Sound ∧ Coefficients.Moderate ((V i).pull f).P ∧
        Period.LevelFour ((V i).pull f).toArithmeticSystem ∧
        (∀ s p, (((V i).pull f).fiber s).W p = std (-(w i)) (-p)) ∧
        ∀ s, (((V i).pull f).fiber s).F = push (((V i).pull f).P s).val (std (d i)) := by
  obtain ⟨H, f, hf, hfin, het, four⟩ :=
    level_four_family (n := fun i => n i) (fun i => (V i).toArithmeticSystem) tests cover
  exact ⟨H, f, hf, hfin, het, fun i =>
    ⟨(hv i).pull f, Coefficients.Moderate.pull (hp i) f, four i,
      fun s p => W i (f.lift s) p, fun s => F i (f.lift s)⟩⟩

end SectionConjecture.LogBound.PlaneAnchor.Transport
