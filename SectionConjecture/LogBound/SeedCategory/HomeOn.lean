import OAI.AlgebraicGeometry.ZilberPink.Availability.ScaleBounds
import SectionConjecture.LogBound.SeedCategory.AlgebraicHome
import SectionConjecture.LogBound.SeedCategory.FixedHome

/-!
# A nonempty measured stage above a fixed ordinary reference

Choose the reference in the inlet before the index and the scale.
The bounds on the return jumps are required only at this reference.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedCategory

open OAI.AlgebraicGeometry.ZilberPink Availability Period Nonstandard Transport
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems HodgeBounds

/-- The prescribed scale can be used at one fixed principal-open mark.
In particular all the picks can be measured. -/
def HomeOn (Z : SystemData) (r : Z.X.H.A) : Prop :=
  ∃ a : Z.X.H.Mark, Z.X.H.loc a r ≠ 0 ∧ Z.X.Here a ∧
    ∀ᵂ M, ∀ [AutWorld M] [IndexWorld M] {k α b₀ b₁ C : ★ℝ},
    IntervalOK k α b₀ b₁ → Limited C → 1 ≤ C →
    ∃ (S : Scale) (v : S.Pick → Jump ☆Z),
      S.k = k ∧ S.b₀ = b₀ ∧ S.b₁ = b₁ ∧ S.C = C ∧ Stage S ☆Z ✧a v ∧
      Nonempty S.Pick ∧ (∀ p, ☆((⬡(v p)).y = a)) ∧ ∀ p, LowJump ☆Z S.k (v p)

theorem home_on (Z : SystemData) (good : Z.X.Good) {r : Z.X.H.A} (hr : r ≠ 0) :
    HomeOn Z r := by
  obtain ⟨a, D, fin, hD, hi, live, here, val⟩ := algebraic_home Z good hr
  refine ⟨a, live, here, ?_⟩
  have fix := FixedHome.stage D Z a val hD hi here
  eventually M =>
  intro _ _ k α b₀ b₁ C ok small lower
  obtain ⟨S, v, hk, h₀, h₁, hC, stage, land, paid⟩ := ‡fix ok small lower
  exact ⟨S, v, hk, h₀, h₁, hC, stage, ‡Scale.Good.pick stage.good, land, paid⟩

end SectionConjecture.LogBound.SeedCategory
