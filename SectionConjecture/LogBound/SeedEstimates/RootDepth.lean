import SectionConjecture.LogBound.SeedEstimates.ColdLevels
import SectionConjecture.LogBound.SeedEstimates.LandingTurns

/-!
# The cold action of the ordinary plan

For #2721, #3672 step 6, trmark 345–346. Take the integral matrices
from the ordinary plan on the selected landing. The zero logarithm
at its root makes the comparison independent of the turn there.
Compare two such readings with the same prescribed endpoint marks.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Transport Motion

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {D E : Subtype P} {N : Generators D} {B : Tests N}
    {I : Type} [DecidableEq I] [Fintype I]
    {X : Panel 2 E.1 I} {F : ModuleFlag K I}
    {s : LivePlan (admissible D B.selection) E}
    {p : CentralPlan (admissible D B.selection) E X F s}
    {J : Type} [Fintype J] [DecidableEq J] {m n : ℕ}

/-- The comparison required by `ArithmeticMarking.turn_band_graph` for
any turn supplied by the original plan in its own basis. -/
theorem CentralPlan.read_turn (p : CentralPlan (admissible D B.selection) E X F s)
    {u q : EmbeddingReturn E.1} {x : ℤ → GL s.root.n.α ℤ_[2]}
    (h : s.plan.IntegralTurns (fun _ => 1) (atLanding u) q x) (i : ℤ) :
    liftTurn (x i) = Motion.read (frame (s.plan.basis (fun _ => 1))) (p.source.tr q.x q.y q.route) := by
  have eq := (Plan.IntegralTurns.shows _ h i).1
  rw [p.root_move] at eq
  exact eq

/-- Retain the whole integral calculation, including the right quotient
at every node. The comparison at the root is independent of the turn. -/
theorem CentralPlan.root_turns (p : CentralPlan (admissible D B.selection) E X F s)
    (u q : EmbeddingReturn E.1) (e : u.y = q.y) :
    ∃ x, s.plan.IntegralTurns (fun _ => 1) (atLanding u) q x ∧ ∀ i,
      liftTurn (x i) = Motion.read (frame (s.plan.basis (fun _ => 1))) (p.source.tr q.x q.y q.route) ∧
      x i * (x 0)⁻¹ = 1 := by
  obtain ⟨x, h⟩ := s.integral_landing u q e
  have eq := p.read_turn h
  refine ⟨x, h, fun i => ⟨eq i, ?_⟩⟩
  have hi : x i = x 0 := ArithmeticSystem.Integral.up_injective ((eq i).trans (eq 0).symm)
  rw [hi, mul_inv_cancel]

/-- The two losses add for the issued turns of the original plan.
Both routes are retained. Equality of the two marks at each end
is an explicit premise, independent of equality of any field values. -/
theorem CentralPlan.ArithmeticMarking.landing_depth (a : p.ArithmeticMarking)
    (b : Module.Basis J ℤ (a.adjusted m n)) (hm : 0 < m) (hn : 0 < n) :
    ∃ c : ℕ, ∀ (l : ℕ) (q t : EmbeddingReturn E.1), q.x = t.x → q.y = t.y →
      ∀ (u u' : EmbeddingReturn E.1) (x y : ℤ → GL s.root.n.α ℤ_[2]),
      s.plan.IntegralTurns (fun _ => 1) (atLanding u) q x →
      s.plan.IntegralTurns (fun _ => 1) (atLanding u') t y →
      ∀ i j,
      GeneralLinearGroup.map (PadicInt.toZModPow (l + (↑(m * n) : ℤ_[2]).valuation + c)) (x i) =
        GeneralLinearGroup.map (PadicInt.toZModPow (l + (↑(m * n) : ℤ_[2]).valuation + c)) (y j) →
      GeneralLinearGroup.map (PadicInt.toZModPow l) (a.markedMatrix b q.x q.y q.route) =
        GeneralLinearGroup.map (PadicInt.toZModPow l) (a.markedMatrix b t.x t.y t.route) := by
  obtain ⟨c, hc⟩ := a.turn_depth (s.plan.basis (fun _ => 1)) b hm hn
  refine ⟨c, ?_⟩
  rintro l ⟨v, w, φ, hφ⟩ ⟨v', w', ψ, hψ⟩ e f u u' x y hx hy i j he
  change v = v' at e
  change w = w' at f
  subst v' w'
  exact hc l v w _ _ _ _ (p.read_turn hx i) (p.read_turn hy j) he

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
