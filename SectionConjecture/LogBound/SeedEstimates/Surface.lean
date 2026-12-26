import SectionConjecture.LogBound.MarkedCharts.RootLaw
import SectionConjecture.LogBound.SeedEstimates.Wire
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PuiseuxBounds.Stock
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.LoopCalibration
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.UniformContinuity
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.TaylorVariationProof
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.VerticalDerivative

/-!
# Uniform gate bounds from marked surfaces

Proof-SeedSquare §4, Arithmetic estimates Lemma 11.3. Use the
root extension law for the marked charts to obtain the analytic
estimates for gates of bounded width on a common surface.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds Schanuel
open Presentation Filter VolumeComparison
open HodgeBounds HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open CompositeHeights PuiseuxBounds MarkedSystems Jet

/-- The continuity theorem for compiled expressions, including
the uniform estimate before fixing the replica number. -/
theorem sounding : Jet.Sounding := by
  have hp := PuiseuxBounds.Principle.of_prerequisites MarkedCharts.rootLaw
  have hs : Jet.Seam := Jet.Seam.of_prerequisites Jet.Thin.of_prerequisites hp
  exact Jet.Sounding.of_prerequisites (Jet.Ripple.of_prerequisites
    (Jet.Swell.of_prerequisites (Jet.Clarity.of_prerequisites hs)))

variable [Digit] [OriginalSpaceLaws]
    {k : ℝ} {K : Type} [Field K] {P : SeedTable} {M : ℕ → Reg ℕ}
    (c : GateScale k) (ℓ : PrescribedBranch K) (σ : K →+* ℂ)
    (g : ∀ n, (counter k M n).GateEvaluation P (Fleet Bool K))

/-- One modulus for all the gates of this order at each fixed
expression depth. The predicate on the gates can vary with n. -/
def GateModulus : Prop :=
  ∃ F : ℕ → ∀ X : Reg ℕ, Fleet Bool K X → Prop,
    (∀ n z, F n _ (g n z)) ∧ ∀ D : ℕ, ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧
      ∀ n, Reverb D ε ρ (signal k n) ℓ σ c.pod (F n)

variable {c ℓ σ g}

/-- A common marked surface and width bounds for the arithmetic
steps give the gate modulus at the actual scale. -/
theorem GateModulus.of_surface
    {A I : Type} [CommRing A] [Algebra ℚ A] [Algebra.Smooth ℚ A]
    {B : I → Build A} {m : Option (Sheet A)} {V : I → Finset A} {u : Rig B}
    {L : ℕ} {τ : qbar →+* ℂ} {φ : K →+* qbar} {α β : ℝ}
    (surf : Surface m V u L τ ℓ.S) (hα : 0 < α) (hβ : 0 < β) (hd : ℓ.d = u.e)
    (built : ∀ n z, Built m V u L α β (signal k n) φ c.pod _ (g n z)) :
    GateModulus c ℓ (τ.comp φ) g := by
  refine ⟨_, built, fun D ε he => ?_⟩
  obtain ⟨ρ, hr, hv⟩ := sounding.reverb surf hα hβ D he
  exact ⟨ρ, hr, fun n => hv φ ℓ hd rfl c.pod (signal_pos (one_lt_two.trans_le c.large) n)⟩

end
end SectionConjecture.LogBound.SeedEstimates
