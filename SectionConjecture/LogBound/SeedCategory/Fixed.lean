import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.SystemMaps
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.AdmissiblePlots
import SectionConjecture.LogBound.SeedCategory.Register

/-!
# Reading a fixed panel map at a geometric tangent stage
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedCategory

open OAI.AlgebraicGeometry.ZilberPink FlagGeneration FlagRealization
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Period Availability Nonstandard Transport
open OAI.NumberTheory.Transcendence.Groups (FI)
open GeometricDetection

private theorem nonempty_panel {H : Hall} {I : Type} [DecidableEq I] [Fintype I] :
    Nonempty (Panel 2 H I) := ⟨Panel.powers _ _ _ 0⟩

attribute [local instance] nonempty_panel

/-- A fixed panel in the externalization of its own finite set of indices. -/
abbrev fixedPanel [M : World] [Arith M] (X : SystemData) {i : FI}
    (U : Panel 2 X.X.H i) : AtPanel ☆X (Ix.E ☆i) := ✧U

abbrev AtArrow [M : World] {X : InternalSystem} {I J : Type} [FrameIx I] [FrameIx J]
    (U : AtPanel X I) (V : AtPanel X J) := ★(U.Map V)

/-- Internalize the given arrow in the chosen (constant) frames. -/
abbrev fixedMap [M : World] [Arith M] (X : SystemData) {i j : FI}
    {U : Panel 2 X.X.H i} {V : Panel 2 X.X.H j} (m : U.Map V) :
    AtArrow (fixedPanel X U) (fixedPanel X V) := ✧m

/-- Each fixed map is read at every geometric tangent stage. The rational
coefficients have a fixed height bound, and the finite list of de Rham
entries belongs to a common stage of the coordinate ring. -/
theorem read_fixed (X : SystemData) (hx : X.X.Good) {i j : FI}
    {U : Panel 2 X.X.H i} {V : Panel 2 X.X.H j} (m : U.Map V) :
    ∀ᵂ M, ∀ {S : Scale} {g : JumpContext S ☆X} {t : Test S ☆X},
      TangentStage S ☆X g.x g.j t →
      ReadMap g t (U := fixedPanel X U) (V := fixedPanel X V) (fixedMap X m) := by
  obtain ⟨b, hb⟩ := finite_program_depth X.X hx (Function.uncurry m.dR)
  obtain ⟨a, ha⟩ := GrowthBounds.HeightBound.exists_height m.β
  eventually M =>
  intro S g t c
  constructor
  · intro r s
    apply ‡GrowthBounds.HeightBound.standard_rat (‡(standard_fixed a))
    unfold fixedMap fixedPanel
    transfer +merge
    exact ha r s
  · intro r s
    apply ‡accepted c (‡(standard_fixed b))
    unfold fixedMap fixedPanel
    transfer +merge
    exact hb (r, s)

/-- Keep the internal system and both panels in the dependent type of the map. -/
abbrev Monic [M : World] [Arith M] {X : InternalSystem} {I J : Type} [FrameIx I] [FrameIx J]
    {U : AtPanel X I} {V : AtPanel X J} (m : AtArrow U V) : Prop := ☆m.Mono

abbrev Epic [M : World] [Arith M] {X : InternalSystem} {I J : Type} [FrameIx I] [FrameIx J]
    {U : AtPanel X I} {V : AtPanel X J} (m : AtArrow U V) : Prop := ☆m.Epi

theorem fixed_mono (X : SystemData) {i j : FI}
    {U : Panel 2 X.X.H i} {V : Panel 2 X.X.H j} {m : U.Map V} (h : m.Mono) :
    ∀ᵂ M, Monic (fixedMap X m) := by
  eventually M =>
  unfold Monic fixedMap fixedPanel
  transfer +merge
  exact h

theorem fixed_epi (X : SystemData) {i j : FI}
    {U : Panel 2 X.X.H i} {V : Panel 2 X.X.H j} {m : U.Map V} (h : m.Epi) :
    ∀ᵂ M, Epic (fixedMap X m) := by
  eventually M =>
  unfold Epic fixedMap fixedPanel
  transfer +merge
  exact h

end SectionConjecture.LogBound.SeedCategory
