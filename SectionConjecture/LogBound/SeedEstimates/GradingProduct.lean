import SectionConjecture.LogBound.SeedEstimates.CentreGradings
import SectionConjecture.LogBound.SeedEstimates.OrderedMatch
import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.Blocks

/-!
# The Betti grading at a marked return

Keep the internal point comparison with its ordered index. This is the
witness used for the grading square at the same mark through the tree.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid Transport OrdinaryTree MatrixApprox

variable {P : Type} {m n : FI}

theorem GradingAt.tensor (A : P → PointComparison m) (B : P → PointComparison n) :
    ∀ᵂ M, ∀ [IndexWorld M] {I J : Type} [Fintype I] [DecidableEq I] [FrameIx I]
      [Fintype J] [DecidableEq J] [FrameIx J] {p : ★P}
      {G : GL I (★ℂ)} {H : GL J (★ℂ)}, GradingAt A p G → GradingAt B p H →
      GradingAt (m := FI.of (m.α × n.α)) (fun y => (A y).tensor (B y)) p (glTens (G,H)) := by
  eventually M =>
  intro _ I J _ _ _ _ _ _ p G H ha hb
  obtain ⟨a, h, rfl⟩ := ha
  obtain ⟨b, k, rfl⟩ := hb
  refine ⟨✧((⬡a).tensor ⬡b), ?_, ?_⟩
  · transfer +merge [h, k]
    cases h
    cases k
    rfl
  · symm
    lin_transfer
    exact PointComparison.H_tensor ..

theorem GradingAt.dual (B : P → PointComparison n) :
    ∀ᵂ M, ∀ [IndexWorld M] {I : Type} [Fintype I] [DecidableEq I] [FrameIx I]
      {p : ★P} {H : GL I (★ℂ)}, GradingAt B p H →
      GradingAt (m := n) (fun y => (B y).dual) p (glDual H) := by
  eventually M =>
  intro _ I _ _ _ p H hb
  obtain ⟨b, h, rfl⟩ := hb
  refine ⟨✧((⬡b).dual), ?_, ?_⟩
  · transfer +merge [h]
    cases h
    rfl
  · symm
    lin_transfer
    exact PointComparison.H_dual ..

theorem GradingAt.unit :
    ∀ᵂ M, ∀ [IndexWorld M] (p : ★P),
      GradingAt (m := FI.of Unit) (fun _ => PointComparison.unit) p (1 : GL Unit (★ℂ)) := by
  eventually M =>
  intro _ p
  refine ⟨✧PointComparison.unit, ?_, ?_⟩
  · transfer
    rfl
  · symm
    lin_transfer
    exact PointComparison.H_unit

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
