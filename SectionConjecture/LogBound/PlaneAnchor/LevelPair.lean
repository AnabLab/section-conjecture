import SectionConjecture.LogBound.PlaneAnchor.LevelFamily

/-!
# Simultaneous level four for the two comparison panels

Combine the two sets of indices before choosing the cover, retaining
the original ranks and bases on both sides.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Transport

open AlgebraicGeometry
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink
open Topology

variable {S : Hall}

/-- Two finite families of dyadic systems share one pointed level cover. -/
theorem level_four_families {ι κ : Type*} [Finite ι] [Finite κ]
    {n : ι → Type} {m : κ → Type}
    [nf : ∀ i, Fintype (n i)] [nd : ∀ i, DecidableEq (n i)]
    [mf : ∀ j, Fintype (m j)] [md : ∀ j, DecidableEq (m j)]
    (V : ∀ i, ArithmeticSystem 2 S (n i)) (W : ∀ j, ArithmeticSystem 2 S (m j))
    (tv : ∀ i, ∃ T : Finset (Site.FTest (EtSite (Sp S.A))),
      ∀ (H : Hall) [PathConnectedSpace H.Mark] (f : Pass H S) (s : H.Mark),
        (∀ (r : H.Route (H.loc s) (H.loc s)) (t), t ∈ T →
          (f.sendLift s s r).test t = Equiv.refl _) →
        Period.LevelFour ((V i).pull f))
    (tw : ∀ j, ∃ T : Finset (Site.FTest (EtSite (Sp S.A))),
      ∀ (H : Hall) [PathConnectedSpace H.Mark] (f : Pass H S) (s : H.Mark),
        (∀ (r : H.Route (H.loc s) (H.loc s)) (t), t ∈ T →
          (f.sendLift s s r).test t = Equiv.refl _) →
        Period.LevelFour ((W j).pull f))
    (cover : ∀ U : Set (S.Route S.a S.a), U ∈ 𝓝 (.refl _) →
      ∃ (H : Hall) (f : Pass H S), f.Pointed ∧ f.ψ.Finite ∧ f.ψ.Etale ∧
        ∃ e : f.pt H.a = S.a, ∀ r : H.Route H.a H.a, f.send e e r ∈ U) :
    ∃ (H : Hall) (f : Pass H S), f.Pointed ∧ f.ψ.Finite ∧ f.ψ.Etale ∧
      (∀ i, Period.LevelFour ((V i).pull f)) ∧ ∀ j, Period.LevelFour ((W j).pull f) := by
  let _ : ∀ a, Fintype (Sum.elim n m a) :=
    Sum.rec (motive := fun a => Fintype (Sum.elim n m a)) nf mf
  let _ : ∀ a, DecidableEq (Sum.elim n m a) :=
    Sum.rec (motive := fun a => DecidableEq (Sum.elim n m a)) nd md
  let A : ∀ a, ArithmeticSystem 2 S (Sum.elim n m a) :=
    Sum.rec (motive := fun a => ArithmeticSystem 2 S (Sum.elim n m a)) V W
  obtain ⟨H, f, hp, hf, he, h⟩ := level_four_family (n := Sum.elim n m) A (by
    rintro (i | j)
    · exact tv i
    · exact tw j) cover
  exact ⟨H, f, hp, hf, he, fun i => h (.inl i), fun j => h (.inr j)⟩

/-- Put two systems of possibly different ranks at level four by the same pass. -/
theorem level_four_pair {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (V : ArithmeticSystem 2 S n) (W : ArithmeticSystem 2 S m)
    (tv : ∃ T : Finset (Site.FTest (EtSite (Sp S.A))),
      ∀ (H : Hall) [PathConnectedSpace H.Mark] (f : Pass H S) (s : H.Mark),
        (∀ (r : H.Route (H.loc s) (H.loc s)) (t), t ∈ T →
          (f.sendLift s s r).test t = Equiv.refl _) →
        Period.LevelFour (V.pull f))
    (tw : ∃ T : Finset (Site.FTest (EtSite (Sp S.A))),
      ∀ (H : Hall) [PathConnectedSpace H.Mark] (f : Pass H S) (s : H.Mark),
        (∀ (r : H.Route (H.loc s) (H.loc s)) (t), t ∈ T →
          (f.sendLift s s r).test t = Equiv.refl _) →
        Period.LevelFour (W.pull f))
    (cover : ∀ U : Set (S.Route S.a S.a), U ∈ 𝓝 (.refl _) →
      ∃ (H : Hall) (f : Pass H S), f.Pointed ∧ f.ψ.Finite ∧ f.ψ.Etale ∧
        ∃ e : f.pt H.a = S.a, ∀ r : H.Route H.a H.a, f.send e e r ∈ U) :
    ∃ (H : Hall) (f : Pass H S), f.Pointed ∧ f.ψ.Finite ∧ f.ψ.Etale ∧
      Period.LevelFour (V.pull f) ∧ Period.LevelFour (W.pull f) := by
  obtain ⟨H, f, hp, hf, he, hv, hw⟩ :=
    level_four_families (n := fun _ : Unit => n) (m := fun _ : Unit => m)
      (fun _ => V) (fun _ => W) (fun _ => tv) (fun _ => tw) cover
  exact ⟨H, f, hp, hf, he, hv (), hw ()⟩

end SectionConjecture.LogBound.PlaneAnchor.Transport
