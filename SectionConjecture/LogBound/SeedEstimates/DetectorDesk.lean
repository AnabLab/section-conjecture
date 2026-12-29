import SectionConjecture.LogBound.SeedEstimates.OnDesk

/-!
# Realize the actual generator on the refined desk

Trmark 188–211. Use the same selected variation at the same marking
for the input and its dual. The chain of passes follows the request
before fixing any arithmetic path.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Transport Period Motion

variable {K : IntermediateField ℚ ℂ} {P : Desk K → Prop} {d D E : Subtype P}

theorem RefinementChain.exists_pull {I : Type} [Fintype I] [DecidableEq I]
    (l : RefinementChain D E) (X : ArithmeticSystem 2 D.1 I) :
    ∃ Y : ArithmeticSystem 2 E.1 I, ∀ q : EmbeddingReturn E.1,
      q.move Y = (l.back q).move X := by
  induction l with
  | nil => exact ⟨X, fun _ => rfl⟩
  | @step D E F i l ih =>
    let f := Desk.arrow (show D.1 ≤ E.1 from i)
    obtain ⟨Y, hY⟩ := ih (X.pull f)
    exact ⟨Y, fun q => (hY q).trans ((l.back q).pass_move f X).symm⟩

variable [Tangent.Current] {N : Generators d} {B : Tests N}

theorem PairRequest.onDesk (r : PairRequest B E) :
    OnDesk r.input.shot 1 := by
  let Z := r.Y.c.panel.toArithmeticSystem
  obtain ⟨X, hx⟩ := r.chain.exists_pull ((Z.pull r.w.j).pull r.f)
  have active : OnDesk (fun q => r.Y.shot (r.mark q)) 1 := by
    apply onDesk_one _ _ X
    · intro q
      rw [hx, ← EmbeddingReturn.pass_move, ← EmbeddingReturn.pass_move]
      change (r.mark q).move Z = (r.Y.shot (r.mark q)).move 0
      simp [PointComparison.move, PointComparison.flow, HodgeEstimate.shot, EmbeddingReturn.shot, Z]
    · intro q n
      obtain ⟨_, good, _⟩ := r.selected.windowed
      obtain ⟨_, _, _, _, e⟩ := detector_turns r.Y good.periodVariation (r.mark q)
      exact ⟨_, e n⟩
  rw [r.input_eq]
  exact active.tensor active.dual

theorem onDesk_of_admissible {s : Input E.1.A (EmbeddingReturn E.1)}
    (h : admissible d B.selection E s) : OnDesk s.shot 1 := by
  obtain ⟨t⟩ := h
  refine t.foldAt (fun a => OnDesk a.shot 1) ?_ ?_
    (fun _ u => u.dual) (fun _ _ u v => u.tensor v) .nil
  · intro _ _ _ _ _ _ _ _ _ r _ regular chosen chain
    let a : PairRequest B E := ⟨_, _, _, _, _, _, _, _, r, regular, Classical.choice chosen, chain⟩
    exact a.onDesk
  · change OnDesk (fun _ : EmbeddingReturn E.1 => PointComparison.unit) 1
    refine onDesk_one _ ?_ (Panel.tate 2 E.1 0).toArithmeticSystem ?_
    · exact fun _ _ => ⟨1, by rw [_root_.map_one, PointComparison.move_unit]⟩
    · intro q
      have e := congrArg PointComparison.tr (EmbeddingReturn.shot_unit q)
      rw [PointComparison.move_unit]
      exact e

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
