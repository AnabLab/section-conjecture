import SectionConjecture.LogBound.AbelianPanel.Standard
import SectionConjecture.LogBound.PlaneAnchor.LevelFamily
import OAI.AlgebraicGeometry.ZilberPink.Jacobi.PeriodGeneration.PeriodSystem
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.Pullback

/-!
# The good abelian system on a common level-four cover

No degeneration witness for the abelian panel is needed to wrap it.
The cover can be chosen for a whole finite family before this step.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems Cell Module Groups Topology
open OAI.AlgebraicGeometry.ZilberPink Jacobi.PeriodGeneration

namespace SectionConjecture.LogBound.AbelianPanel.Standard

variable {H : Hall} {G : AGp (Sp H.E)} {E : G.VecExt}
    {Z : E.total.pt (Sp.pt (algebraMap H.E H.A))}
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {a : Basis ι ℚ ((single G.alg).HB (base H) ℚ 1)}
    {L : C(H.Mark, E.total.Lie (base H))} (A : Standard E Z a L)

/-- Use the supplied cover, in particular the one chosen for all generators. -/
theorem good_on {J : Hall} (f : Pass J H)
    (four : Period.LevelFour (A.F.P.pull f).toArithmeticSystem) :
    ∃ i, ∃ b : Box (n := FI.of (Unit ⊕ ι)) i (A.F.P.pull f), b.X.Good :=
  wrap (n := FI.of (Unit ⊕ ι)) (A.F.P.pull f) (A.F.sound.pull f)
    (Coefficients.Moderate.pull A.regular f) four relativeWeight (relativeGrade A.support)
    (fun s => A.weight (f.lift s)) (fun s => A.filtration (f.lift s))

/-- Obtain the cover for the abelian generator from the finite tests
and the pointed cover existence statement. -/
theorem level_good
    (tests : ∃ T : Finset (Site.FTest (EtSite (Sp H.A))),
      ∀ (J : Hall) [PathConnectedSpace J.Mark] (f : Pass J H) (s : J.Mark),
        (∀ (r : J.Route (J.loc s) (J.loc s)) (t), t ∈ T →
          (f.sendLift s s r).test t = Equiv.refl _) →
        Period.LevelFour (A.F.P.toArithmeticSystem.pull f))
    (cover : ∀ U : Set (H.Route H.a H.a), U ∈ 𝓝 (.refl _) →
      ∃ (J : Hall) (f : Pass J H), f.Pointed ∧ f.ψ.Finite ∧ f.ψ.Etale ∧
        ∃ e : f.pt J.a = H.a, ∀ r : J.Route J.a J.a, f.send e e r ∈ U) :
    ∃ (J : Hall) (f : Pass J H), f.Pointed ∧ f.ψ.Finite ∧ f.ψ.Etale ∧
      Period.LevelFour (A.F.P.pull f).toArithmeticSystem ∧
      ∃ i, ∃ b : Box (n := FI.of (Unit ⊕ ι)) i (A.F.P.pull f), b.X.Good := by
  obtain ⟨J, f, pt, fin, et, four⟩ :=
    PlaneAnchor.Transport.level_four A.F.P.toArithmeticSystem tests cover
  exact ⟨J, f, pt, fin, et, four, A.good_on f four⟩

end SectionConjecture.LogBound.AbelianPanel.Standard
