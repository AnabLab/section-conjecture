import SectionConjecture.LogBound.SeedEstimates.DisplacedLeaf
import OAI.AlgebraicGeometry.ZilberPink.Availability.PairedSymbols

/-!
# Regularity and phase bounds for the two paired readings

Use the same estimate at a reference pick and at a displaced landing.
The bound on the phase radius also controls variation from the centre.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid PadCalculus Transport Transport.Scale

/-- Pairing the first sample with the dual of the second preserves regularity. -/
theorem regular_pair : ∀ᵂ M, ∀ [IndexWorld M]
    {I : Type} [Fintype I] [DecidableEq I] [FrameIx I] {x y : Sm (ixOf I)},
    ☆x.Regular → ☆y.Regular → Displaced.SeedRegular (Displaced.pairSeed x y) := by
  eventually M =>
  intro _ I _ _ _ x y x₀ y₀
  unfold Displaced.SeedRegular Displaced.pairSeed Displaced.tensSeed Displaced.dualSeed
  transfer [x₀, y₀]
  exact x₀.tensor y₀.dual

/-- The radius bound gives the cost and puts the phase inside the small disc. -/
theorem bounds_at_phase : ∀ᵂ M, ∀ [IndexWorld M] [AutWorld M] [BandRules M]
    {S : Transport.Scale} {β : ★ℝ} (h : S.Phase β)
    {b : ★Arena} {d : ℕ} (_o : OrientationData S.k β b d),
    Holds (vague S.k β 1) h.s ∧ InSmallDisc (Poly S.k) h.s := by
  eventually M =>
  intro _ _ _ S β h b d o
  have := o.giant
  have := o.giant'
  have cost : Holds (vague S.k β 1) h.s := by
    have c0 : Cost (swell S.k β) (-1) (S.rs β) := by
      rw [Scale.rs, RealAPI.exp_neg]
      exact Transport.Scale.Good.inv_price o.meter.gap.upper
    exact c0.of_le h.radius.le
  refine ⟨cost, ?_⟩
  exact ((BoundLE.drop o.meter.gap.upper (by norm_num : (-1 : ℝ) < 0)).trans
    o.jump.lift.mist) (ComplexAPI.cnorm_nonneg _) cost

namespace Ordinary

/-- The phase used in the walk lies in the same disc as the paired samples. -/
theorem wet_at_phase : ∀ᵂ M, ∀ [IndexWorld M] [AutWorld M] [BandRules M]
    {S : Transport.Scale} {β : ★ℝ} (h : S.Phase β)
    {b : ★Arena} {d : ℕ} (_o : OrientationData S.k β b d),
    InSmallDisc (Poly S.k) h.s := by
  eventually M =>
  intro _ _ _ S β h b d o
  exact (‡bounds_at_phase h o).2

end Ordinary
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
