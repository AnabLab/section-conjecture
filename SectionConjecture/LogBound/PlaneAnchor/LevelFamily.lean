import OAI.AlgebraicGeometry.ZilberPink.Period.System
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.MarkedSpreads
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PathAction
import OAI.NumberTheory.Transcendence.Deep.Lisse.Paths

/-!
# One pointed finite étale cover for level four

Intersect the open stabilizers of the finite tests of all the systems
before choosing a cover. The pointed lift identifies the test at the
upstairs origin with the test on loops at the chosen complex point.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Transport

open AlgebraicGeometry
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink
open Topology Filter

variable {J : Hall}

private lemma send_at {H : Hall} (f : Pass H J) {x x' : H.Pt} {y y' : J.Pt}
    (hx : x' = x) (hy : y' = y) (e : f.pt x = y) (e' : f.pt x' = y')
    (t : Site.FTest (EtSite (Sp J.A)))
    (ht : ∀ r : H.Route x x, (f.send e e r).test t = Equiv.refl _)
    (r : H.Route x' x') : (f.send e' e' r).test t = Equiv.refl _ := by
  subst x' y'
  exact ht r

/-- A common pointed cover for a finite family of dyadic systems of arbitrary ranks. -/
theorem level_four_family {ι : Type*} [Finite ι] {n : ι → Type}
    [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] (V : ∀ i, ArithmeticSystem 2 J (n i))
    (tests : ∀ i, ∃ T : Finset (Site.FTest (EtSite (Sp J.A))),
      ∀ (H : Hall) [PathConnectedSpace H.Mark] (f : Pass H J) (s : H.Mark),
        (∀ (r : H.Route (H.loc s) (H.loc s)) (t), t ∈ T →
          (f.sendLift s s r).test t = Equiv.refl _) →
        Period.LevelFour ((V i).pull f))
    (cover : ∀ U : Set (J.Route J.a J.a), U ∈ 𝓝 (.refl _) →
      ∃ (H : Hall) (f : Pass H J), f.Pointed ∧ f.ψ.Finite ∧ f.ψ.Etale ∧
        ∃ e : f.pt H.a = J.a, ∀ r : H.Route H.a H.a, f.send e e r ∈ U) :
    ∃ (H : Hall) (f : Pass H J), f.Pointed ∧ f.ψ.Finite ∧ f.ψ.Etale ∧
      ∀ i, Period.LevelFour ((V i).pull f) := by
  choose T hT using tests
  let U : Set (J.Route J.a J.a) := {g | ∀ i, ∀ t ∈ T i, g.test t = Equiv.refl _}
  have hU : U ∈ 𝓝 (.refl _) := by
    change ∀ᶠ g : J.Route J.a J.a in 𝓝 (.refl _), ∀ i, ∀ t ∈ T i, g.test t = Equiv.refl _
    refine eventually_all.mpr fun i => (T i).eventually_all.mpr fun t _ => ?_
    have ht : IsLocallyConstant (fun g : J.Route J.a J.a => g.test t) :=
      Site.FPath.locallyConstant_test t
    exact (IsLocallyConstant.iff_isOpen_fiber.mp ht (Equiv.refl _)).mem_nhds rfl
  obtain ⟨H, f, hf, hfin, het, e, he⟩ := cover U hU
  refine ⟨H, f, hf, hfin, het, fun i => hT i H f H.zero ?_⟩
  intro r t ht
  have hy : J.loc (f.lift H.zero) = J.a := (congrArg J.loc hf).trans J.loc_zero
  exact send_at f H.loc_zero hy e (f.loc_lift H.zero).symm t (fun p => he p i t ht) r

/-- Shrink one marked dyadic system to level four. -/
theorem level_four {n : Type} [Fintype n] [DecidableEq n] (V : ArithmeticSystem 2 J n)
    (tests : ∃ T : Finset (Site.FTest (EtSite (Sp J.A))),
      ∀ (H : Hall) [PathConnectedSpace H.Mark] (f : Pass H J) (s : H.Mark),
        (∀ (r : H.Route (H.loc s) (H.loc s)) (t), t ∈ T →
          (f.sendLift s s r).test t = Equiv.refl _) →
        Period.LevelFour (V.pull f))
    (cover : ∀ U : Set (J.Route J.a J.a), U ∈ 𝓝 (.refl _) →
      ∃ (H : Hall) (f : Pass H J), f.Pointed ∧ f.ψ.Finite ∧ f.ψ.Etale ∧
        ∃ e : f.pt H.a = J.a, ∀ r : H.Route H.a H.a, f.send e e r ∈ U) :
    ∃ (H : Hall) (f : Pass H J), f.Pointed ∧ f.ψ.Finite ∧ f.ψ.Etale ∧
      Period.LevelFour (V.pull f) := by
  obtain ⟨H, f, hf, hfin, het, h⟩ :=
    level_four_family (n := fun _ : Unit => n) (fun _ => V) (fun _ => tests) cover
  exact ⟨H, f, hf, hfin, het, h ()⟩

end SectionConjecture.LogBound.PlaneAnchor.Transport
