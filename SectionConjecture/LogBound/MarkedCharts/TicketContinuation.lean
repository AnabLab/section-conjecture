import SectionConjecture.LogBound.MarkedCharts.Transported

/-!
# Read a relative frame after continuation to the common point

Trmark 372–379 and 397–405. Continue both tickets by the same map.
The chart for the quotient at the common evaluation is independent of
the one used before continuation.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.MarkedCharts.LevelTorsors

open AlgebraicGeometry Matrix
open OAI.AlgebraicGeometry.ZilberPink Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open EtalePathAction (Line)

/-- Simultaneous continuation preserves the relative reading of two
tickets, with the current frame on the left, at any lower level. -/
theorem IsFrameTorsor.relative_continue
    {R : Type} [CommRing R] [ConnectedSpace (PrimeSpectrum R)]
    {x y z : R →+* ℂ} {b l : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    {ρ : Line x x →* GL I ℤ_[2]} {F : Torsor R (GL I (ZMod (2 ^ b)))}
    (hF : IsFrameTorsor ρ b F) (p : Line x y) (q : Line x z)
    (c : Line y z) (hl : l ≤ b) (f g : Sol y F.A) :
    (reduce hl (hF.matrix q (EtalePathAction.sol c f)))⁻¹ *
        reduce hl (hF.matrix q (EtalePathAction.sol c g)) =
      (reduce hl (hF.matrix p f))⁻¹ * reduce hl (hF.matrix p g) := by
  obtain ⟨D, hD⟩ := (F.bijective_pushSol g).surjective f
  have hc : F.pushSol D (EtalePathAction.sol c g) = EtalePathAction.sol c f := by
    rw [← hD]
    exact (EtalePathAction.sol_comp c g (F.act D⁻¹).toAlgHom).symm
  exact (hF.relative q hl hc).trans (hF.relative p hl hD).symm

end SectionConjecture.LogBound.MarkedCharts.LevelTorsors
