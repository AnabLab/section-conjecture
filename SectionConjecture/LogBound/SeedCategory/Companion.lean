import SectionConjecture.LogBound.SeedCategory.Fixed
import SectionConjecture.LogBound.SeedCategory.Recorded
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization.UniformBounds

/-!
# A second system on the same marked cover

The identity branch on coordinates and marks uses the same embedding returns.
Its tangent family therefore records the second panel on the original tests.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedCategory

open OAI.AlgebraicGeometry.ZilberPink FlagGeneration FlagRealization
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Groups
open Period Availability Nonstandard Transport

/-- Change the panel while keeping coordinates, patches and lifts fixed. -/
def companion (X : SystemData) {i : FI} (V : Panel 2 X.X.H i)
    (w d : i → ℤ) (ω : Form X.i i) (k : ℕ) : SystemData :=
  ⟨X.i, X.X.H, X.X.coord, i, V, w, d, ω, X.X.patch, X.X.U, X.X.lift, k⟩

private def companionBranch (X : SystemData) {i : FI} (V : Panel 2 X.X.H i)
    (w d : i → ℤ) (ω : Form X.i i) (k : ℕ) : Branch X (companion X V w d ω k) where
  cut := id
  send := id
  jump := id
  fields := le_rfl
  pos _ := rfl
  here _ h := h
  spec _ := ⟨rfl, rfl, rfl⟩

private abbrev AtBranch [M : World] (X Y : InternalSystem) := ★(Branch X Y)

private theorem companion_plot (X : SystemData) {i : FI} (V : Panel 2 X.X.H i)
    (w d : i → ℤ) (ω : Form X.i i) (k : ℕ) (hv : (companion X V w d ω k).X.Good)
    (j : EmbeddingReturn X.X.H) (t : Plot X.X.H) :
    atTangent (companion X V w d ω k) (t.pt 0) j (sight t ∘ X.X.coord) =
      panelTangent V d w j t := by
  have h : V.conn.map t.hit = ω.atVec (X.X.place (t.pt 0)) (sight t ∘ X.X.coord) :=
    hv.gives t
  rw [panelTangent, h]
  rfl

/-- Use a second system's realization in the original jump context at unchanged cost. -/
theorem companion_pin [Tangent.Current] (X : SystemData) {i : FI} (V : Panel 2 X.X.H i)
    (w d : i → ℤ) (ω : Form X.i i) (k : ℕ) (hv : (companion X V w d ω k).X.Good) :
    ∀ᵂ M, ∀ [AutWorld M] [TwoAdic M] {S : Scale} [Giant S.k] (c : DiscChoices S)
    (g : JumpContext S ☆X) (t : Test S ☆X) (a : ℕ), Through g.x t →
      UniformRealization ☆(companion X V w d ω k) a →
      RealizableFamily (gaugeExponent S c) g.low a
        (panelFamily (I := Ix.E ☆i) g t (fixedPanel X V) ✧d ✧w) := by
  eventually M =>
  intro _ _ S _ c g t a through r
  obtain ⟨b, hb⟩ : ∃ b : AtBranch ☆X ☆(companion X V w d ω k),
      ☆(b = companionBranch X V w d ω k) := by
    transfer
    exact ⟨_, rfl⟩
  obtain ⟨h, ch⟩ := ‡child g b
  refine ‡pass ((r S c h).weaken ch.low le_rfl) ⟨?_, ?_⟩
  · transfer
    rfl
  · intro p D
    have m := ch.move p D
    have y := (through D).1
    have v := ‡tempo_unique (through D).2 (g.tempo D)
    unfold panelFamily fixedPanel
    transfer +merge [m, hb, y, v]
    rw [m.1, m.2.1, m.2.2, hb, ← y, ← v]
    exact heq_of_eq (companion_plot X V w d ω k hv _ _)

end SectionConjecture.LogBound.SeedCategory
