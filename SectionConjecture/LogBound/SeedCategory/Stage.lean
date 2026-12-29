import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization.JumpData
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.Realization
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.AdmissiblePlots
import OAI.AlgebraicGeometry.ZilberPink.Period.RealizeDirection

/-!
# One set of tangent tests for a fixed generator and its comparison maps

Apply the public plot criteria of OAI's geometric detection to the given
jump context. Its zero direction already places every coordinate in the
comparison field. The tests work for all fixed maps on the same base.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedCategory

open OAI.AlgebraicGeometry.ZilberPink FlagGeneration FlagRealization GeometricDetection
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Period Availability Nonstandard Transport

theorem common_tests :
    ∀ᵂ M, ∀ {X : InternalSystem} {S : Scale} (g : JumpContext S X),
      LimitedSize X → ☆X.X.Good →
      ∃ t : Test S X, TangentStage S X g.x g.j t ∧ Through g.x t := by
  eventually M =>
  intro X S g lim good
  have := g.stage.closed
  have criterion := ‡costCriterion
  have coords (i : ★X.i) : ☆(X.X.place ⬡(g.x) i) ∈ S.K := by
    obtain ⟨v, hv, _⟩ := g.tempo 0 i
    suffices e : ☆(X.X.place ⬡(g.x) i) = (v : ★ℂ) from e.symm ▸ v.property
    exact Eq.trans (by transfer; rfl) hv
  obtain ⟨t, ht⟩ := ‡tangentPlots criterion X g.x S.K coords (fun D => by
    obtain ⟨u, hu, vel⟩ := ‡plot_deriv X lim good g.x D
    refine ⟨u, hu, fun i => (vel i).symm.trans ?_⟩
    transfer
    rfl)
  have stage : TangentStage S X g.x g.j t := ⟨g.stage, ht⟩
  exact ⟨t, stage, ‡GeometricDetection.through stage⟩

end SectionConjecture.LogBound.SeedCategory
