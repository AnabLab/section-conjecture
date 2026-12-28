import SectionConjecture.LogBound.SeedEstimates.RequestLift
import SectionConjecture.LogBound.SeedEstimates.LivePlan

/-!
# The actual integral action of a selected detector

Trmark 8–16 and trwindow 92–116. At an ordinary input use the
unit Betti turn of the specified variation and the arithmetic
transport of the marked return on the same original lattice.
The inverse power occurs on the left. The two factors of a pair
use the same mark, including after a chain of passes.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Transport Period
open scoped LaurentSeries

local notation "up₂" => algebraMap ℤ_[2] ℚ_[2]
local notation "rat₂" => algebraMap ℚ ℚ_[2]

variable [Tangent.Current] {I : Type} [Fintype I] [DecidableEq I]

/-- One integral turn matrix and the actual arithmetic transport at
zero give all turns for this same return. -/
theorem detector_turns (X : HodgeEstimate I) (h : X.V.Good) (p : EmbeddingReturn X.B.D) :
    ∃ (T : GL I ℤ) (u : GL I ℤ_[2]),
      GeneralLinearGroup.map (algebraMap ℤ ℚ) T = HodgeMetric.turn X.b X.V.toArithmeticSystem ∧
      GeneralLinearGroup.map up₂ u = (X.shot p).tr ∧
      ∀ n : ℤ, GeneralLinearGroup.map up₂
        ((GeneralLinearGroup.map (Int.castRingHom ℤ_[2]) T) ^ (-n) * u) = (X.shot p).move n := by
  obtain ⟨T, ht⟩ := h.bettiIntegral _ _ (X.b.turn_loc _ _ (X.b.bound_home X.B.D.zero) 1)
  obtain ⟨u, hu⟩ := X.b.funnel.integral_pull h.integral p.x p.y p.route
  have turn : GeneralLinearGroup.map (algebraMap ℤ ℚ) T = HodgeMetric.turn X.b X.V.toArithmeticSystem :=
    ht
  have zero : GeneralLinearGroup.map up₂ u = (X.shot p).tr := hu
  refine ⟨T, u, turn, zero, fun n => ?_⟩
  have change : GeneralLinearGroup.map up₂ (GeneralLinearGroup.map (Int.castRingHom ℤ_[2]) T) =
      GeneralLinearGroup.map rat₂ (HodgeMetric.turn X.b X.V.toArithmeticSystem) := by
    rw [← turn]
    apply Units.ext
    ext i j
    change up₂ (T.val i j : ℤ_[2]) = rat₂ (T.val i j : ℚ)
    rw [map_intCast, map_intCast]
  rw [(X.shot p).move_turn _ X.c.exp, _root_.map_mul, map_zpow, change, zero]

/-- Integrality in the input frame, with no change of coordinates. -/
def OriginalTurns (X : PointComparison I) : Prop :=
  ∀ n : ℤ, ∃ u : GL I ℤ_[2], GeneralLinearGroup.map up₂ u = X.move n

omit [Tangent.Current] in
theorem OriginalTurns.dual {X : PointComparison I} (h : OriginalTurns X) : OriginalTurns X.dual := by
  intro n
  obtain ⟨u, hu⟩ := h n
  exact ⟨glDual u, by rw [map_glDual, hu, PointComparison.move_dual]⟩

omit [Tangent.Current] in
theorem OriginalTurns.tensor {J : Type} [Fintype J] [DecidableEq J]
    {X : PointComparison I} {Y : PointComparison J} (h : OriginalTurns X) (k : OriginalTurns Y) :
    OriginalTurns (X.tensor Y) := by
  intro n
  obtain ⟨u, hu⟩ := h n
  obtain ⟨v, hv⟩ := k n
  exact ⟨glTens (u,v), by rw [map_glTens, hu, hv, PointComparison.move_tensor]⟩

variable {K : IntermediateField ℚ ℂ} {D : Desk K → Prop} {d E : Subtype D}
    {N : Generators d} {B : Tests N}

theorem PairRequest.original_turns (r : PairRequest B E) (q : EmbeddingReturn E.1) :
    OriginalTurns (r.input.shot q) := by
  obtain ⟨_, good, _⟩ := r.selected.windowed
  obtain ⟨T, u, _, _, e⟩ := detector_turns r.Y good.periodVariation (r.mark q)
  have h : OriginalTurns (r.Y.shot (r.mark q)) := fun n => ⟨_, e n⟩
  rw [r.input_eq]
  exact h.tensor h.dual

theorem original_of_admissible {s : Input E.1.A (EmbeddingReturn E.1)}
    (h : admissible d B.selection E s) (q : EmbeddingReturn E.1) :
    OriginalTurns (s.shot q) := by
  obtain ⟨t⟩ := h
  refine t.foldAt (fun a => OriginalTurns (a.shot q)) ?_ ?_
    (fun _ u => u.dual) (fun _ _ u v => u.tensor v) .nil
  · intro _ _ _ _ _ _ _ _ _ r _ regular chosen chain
    let a : PairRequest B E := ⟨_, _, _, _, _, _, _, _, r, regular, Classical.choice chosen, chain⟩
    exact a.original_turns q
  · intro n
    change ∃ u : GL Unit ℤ_[2], GeneralLinearGroup.map up₂ u = PointComparison.unit.move n
    exact ⟨1, by rw [_root_.map_one, PointComparison.move_unit]⟩

theorem LivePlan.original_turns (s : LivePlan (admissible d B.selection) E)
    (q : EmbeddingReturn E.1) : ∀ a ∈ s.plan.inputs, OriginalTurns (a.shot q) :=
  fun a ha => original_of_admissible (s.allowed a ha) q

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
