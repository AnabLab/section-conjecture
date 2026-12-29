import SectionConjecture.LogBound.SeedEstimates.OrderedFlags
import SectionConjecture.LogBound.SeedEstimates.OrderedGauges
import SectionConjecture.LogBound.SeedEstimates.PhaseSample
import SectionConjecture.LogBound.SeedEstimates.IssuedPhases

/-!
# Compare the measured cases to the ordered probe

Trmark 372–378. The displayed lattice already has standard weight.
Choose its gauge before the mark, then compare the two flags and both
gauge directions on each spin using only its own displaced grading.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration
open OAI.NumberTheory.Transcendence Groups Matrix MatrixApprox PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid PadCalculus Transport OrdinaryTree HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open FlagInterpolation hiding ht Maps
open ScalarCopy.Labels (columns)
open scoped LaurentSeries

universe v

variable {R P : Type} [CommRing R] [Tangent.Current] {φ : P → R →+* ℂ}
    {m : FI} {B : P → PointComparison m}
    {F : ∀ (K : Type) [Field K], (R →+* K) → ModuleFlag K⸨X⸩ m}

local notation "J" => Ix.E (columns m)

/-- The four comparisons in the measured premise of M5.admit_measured.
The order of the columns and their weights come from the issue. The
root frames and the centres can vary with the mark. -/
theorem Plan.ordered_spins (d : Plan φ m B F) (l : d.Charts) (u : d.Curves)
    (wt : m.α → ℤ) (N : ℕ) :
    ∀ᵂ M, ∀ [IndexWorld M] [BandRules M] [AutWorld M] [Fintype J] [DecidableEq J]
      {S : Transport.Scale} (j : m.α ≃ J), Coordinates m j → Huge S.k →
      let μ := fun b => (wt (j.symm b) : ℝ) / 2
      ∃ H : GL J (★ℝ), ∃ E : Case J, Active.Markers S.k E μ ∧ GaugeClose (Subpower S.k) H E.D ∧
      ∀ {p : ★ℝ → Prop} [Alcove p] (L : AnalyticFrame p J) (G : Tape (★ℂ) J)
        {β : ★ℝ} {ar : ★Arena} {depth : ℕ} (_o : OrientationData S.k β ar depth)
        (z : ★Spin → ★ℂ), BoundLE p (Subpower (swell S.k β)) →
      ∀ {I : Type} [Fintype I] [DecidableEq I] [FrameIx I] (e : m.α ≃ I), Coordinates m e →
      ∀ {Ctr : Type v} (y : Ctr → ★P) (X : ComparisonFamily S.diagram I)
        (A : ModuleFlag S.K⸨X⸩ I) (D : S.Pick → GL I (★ℝ)) (Φ : NodeFrames S Ctr)
        (c : Ctr) (pick : S.Pick) (Z : GL I (★ℂ)) (ph : ★Spin → S.Phase β),
      d.plays l u y X A D Φ → GradingAt B (y c) Z → ☆(Fits N (B ⬡(y c)).M.F) →
      (∀ t, t ≠ 0 → InSmallDisc p t → L.F t = asFlt ℂ J ✧(d.read l u ⬡(y c) t)) →
      G = asFlt ℂ J ✧((B ⬡(y c)).M.F) →
      Matches (Subpower S.k) (rootK S.k) (ModuleFlag.map (basisMap ℚ e) (std (-wt))) (D pick) →
      (∀ θ, (ph θ).s = z θ) →
      let f := basisMap (★ℤ) (j.symm.trans e).symm
      let b := basisMap (★ℤ) (j.symm.trans e)
      let Y := fun θ => (⟨L.F (z θ), G, H⟩ : Case J)
      let V := fun θ => (⟨Φ c X A D (ph θ).s, quiescent Z, D pick⟩ : Case I)
      (∀ θ, (Y θ).F = push ((f.map zReal).map cxMap) (V θ).F) ∧
      (∀ θ, (Y θ).G = push ((f.map zReal).map cxMap) (V θ).G) ∧
      (∀ θ, ComparisonGauge (Subpower S.k) (V θ).D (Y θ).D (f.map zReal)) ∧
      (∀ θ, ComparisonGauge (Subpower S.k) (Y θ).D (V θ).D (b.map zReal)) := by
  eventually M =>
  intro _ _ _ _ _ S j hj large μ
  obtain ⟨H, E, marker, close, gauges⟩ := ‡(ordered_gauges (m := m) wt) j large
  refine ⟨H, E, marker, close, ?_⟩
  intro p _ L G β ar depth o z sub I _ _ _ e he Ctr y X A D Φ c pick Z ph
    plays grade fit active dorm matched phase f b Y V
  obtain ⟨forward, reverse⟩ := gauges e _ matched
  obtain ⟨left, right⟩ := ‡(Plan.plays.ordered_flags d l u N) j e hj he
    y X A D Φ c Z L G plays grade fit active dorm
  refine ⟨fun θ => ?_, fun _ => right, fun _ => forward, fun _ => reverse⟩
  have wet : InSmallDisc p (ph θ).s :=
    ((BoundLE.drop o.meter.gap.upper (by norm_num : (-1 : ℝ) < 0)).trans sub.mist)
      (ComplexAPI.cnorm_nonneg _) (‡bounds_at_phase (ph θ) o).1
  dsimp only [Y, V]
  rw [← phase θ]
  exact left _ (ph θ).nonzero wet

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
