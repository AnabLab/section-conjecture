import SectionConjecture.LogBound.SeedEstimates.VertexFrames

/-!
# Uniform costs for the evaluated tree at displaced centres

The real gauges and dormant degrees are controlled by the evaluation
alone. The active degree bound comes from the actual moving flags on
the sampling circles. No descent of these flags to a small disc over
the field of coefficients is required.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.OrdinaryTree.Evaluation

open OAI.AlgebraicGeometry.ZilberPink Availability
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid PadCalculus Transport
open FlagInterpolation (Fits)
open scoped LaurentSeries

universe u z

variable [M : World] [Arith M] [BandRules M] [AutWorld M] {S : Transport.Scale}
    [Tangent.Current] {System : Type u} {realizes : Realizes S System} {T : OrdinaryTree System}
    {I : Type} [Fintype I] [DecidableEq I] [FrameIx I]
    {X : ComparisonFamily S.diagram I} {F : ModuleFlag S.K⸨X⸩ I} {D : S.Pick → GL I (★ℝ)}
    [Giant S.k]

/-- The bound on the gauge and the grading of the dormant flag can be
chosen simultaneously for all picks, before choosing a sampling phase. -/
theorem gauge_casts (ev : Evaluation realizes T X F D) :
    S.Admissible D ∧ ∃ r, ∀ t, Casts (X.H t) r := by
  induction ev with
  | fuel ν valid _ _ =>
    obtain ⟨_, _, s, _⟩ := valid
    exact ⟨s.admissible, s.sound.casts⟩
  | plus _ _ ha hb =>
    obtain ⟨⟨m, a⟩, r, x⟩ := ha
    obtain ⟨⟨n, b⟩, s, y⟩ := hb
    refine ⟨⟨max m n, fun p => ?_⟩, max r s, fun p => (x p).sum (y p)⟩
    exact ((a p).relax (.cost (Nat.cast_le.mpr (le_max_left _ _)))).sum
      ((b p).relax (.cost (Nat.cast_le.mpr (le_max_right _ _))))
  | map _ _ hf hs dg ih =>
    obtain ⟨⟨m, gauge⟩, r, h⟩ := ih
    refine ⟨⟨m, fun p => (dg p).bound_rat (gauge p)⟩, r, fun p => ?_⟩
    exact (h p).of_surj (bettiEdge_of_goodMap hf p).H
      ((surjective_mulVec_map_iff ..).mpr ((hf.msurj p).mpr hs))
  | comap _ _ hf hi dg ih =>
    obtain ⟨⟨m, gauge⟩, r, h⟩ := ih
    refine ⟨⟨m, fun p => (dg p).bound_rat (gauge p)⟩, r, fun p => ?_⟩
    exact (h p).of_inj (bettiEdge_of_goodMap hf p).H
      ((injective_mulVec_map_iff ..).mpr ((hf.minj p).mpr hi))
  | reframe _ _ ih => exact ih

/-- The sector spin preserves the degree bounds on both flags. One
budget therefore works at all centres and all their sampling phases. -/
theorem framedCosts_of_fits {Ctr : Type z} (ev : Evaluation realizes T X F D)
    (pk : Ctr → S.Pick) (Φ : NodeFrames S Ctr) {b : ℕ}
    (active : ∀ (c : Ctr) {β : ★ℝ}, β ∈ Set.Icc S.b₀ S.b₁ →
      ∀ u : S.Phase β, Fits b (Φ c X F D u.s)) :
    ∃ m, FramedCosts pk Φ X F D m := by
  obtain ⟨⟨n, gauge⟩, r, dormant⟩ := ev.gauge_casts
  refine ⟨max n (max b r), ?_⟩
  intro c β w u
  exact ⟨((active c w u).mono (by omega)).push (Units.isUnit _),
    ((dormant (pk c)).fits.mono (by omega)).push (Units.isUnit _),
    (gauge (pk c)).relax (.cost (Nat.cast_le.mpr (le_max_left _ _)))⟩

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.OrdinaryTree.Evaluation
