import SectionConjecture.LogBound.SeedEstimates.OrdinaryTreeReplay
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FormalDetection.RealizationCost

/-!
# Rational weights and actual gauges of an ordinary evaluation

The flag below is computed using the evaluated arrows at a single pick, from
the flags of the prescribed fuel occurrences. Identification with a specified
ordinary weight at the geometric root is a separate obligation.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.OrdinaryTree.Evaluation

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink Availability
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid Transport
open scoped LaurentSeries

universe u

variable {System : Type u} [M : World] [Arith M] [BandRules M] [AutWorld M]
  {S : Transport.Scale} [Tangent.Current]
  {realizes : Realizes S System} {T : OrdinaryTree System}
  {I : Type} [Fintype I] [DecidableEq I] [FrameIx I]
  {X : ComparisonFamily S.diagram I} {F : ModuleFlag S.K⸨X⸩ I} {D : S.Pick → GL I (★ℝ)}

/-- Evaluate the leaf weights along the actual rational Betti matrices at this pick. -/
def weight (ev : Evaluation realizes T X F D) (t : S.Pick) :
    (∀ c, ModuleFlag ℚ (ev.node c).J) → ModuleFlag ℚ I := by
  induction ev with
  | fuel => exact fun W => W ()
  | plus _ _ a b =>
    exact fun W => (a (fun c => W (.inl c))).plus (b (fun c => W (.inr c)))
  | @map _ _ _ _ _ _ _ _ _ _ X Y f _ _ _ _ _ _ _ _ a =>
    exact fun W => (a W).map (X.rat Y f t)
  | @comap _ _ _ _ _ _ _ _ _ _ X Y f _ _ _ _ _ _ _ _ b =>
    exact fun W => (b W).comap (X.rat Y f t)
  | reframe _ _ a => exact a

/-- Contributor target. The output uses exactly the gauges of the evaluation. -/
theorem «matches» (ev : Evaluation realizes T X F D) (t : S.Pick)
    (x : (★ℝ)ˣ) (W : ∀ c, ModuleFlag ℚ (ev.node c).J) :
  S.Good → 1 ≤ x.val →
  (∀ c, Matches S.dust x (W c) ((ev.node c).E t)) →
    Matches S.dust x (ev.weight t W) (D t) := by
  intro hS hx
  have : Giant S.k := ⟨hS.k⟩
  induction ev with
  | fuel => exact fun h => h ()
  | plus _ _ ha hb =>
    exact fun h => (ha _ fun c => h (.inl c)).sum (hb _ fun c => h (.inr c))
  | map _ _ _ _ dg ha => exact fun h => (ha W h).map hx (dg t)
  | comap _ _ _ _ dg hb => exact fun h => (hb W h).comap hx (dg t)
  | reframe _ _ ha => exact ha W

end

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.OrdinaryTree.Evaluation
