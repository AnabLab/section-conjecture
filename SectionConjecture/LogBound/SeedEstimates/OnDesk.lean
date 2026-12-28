import SectionConjecture.LogBound.SeedEstimates.SectionAction
import SectionConjecture.LogBound.SeedEstimates.LeafTurns

/-!
# The arithmetic system of a marked comparison

Trmark 188–211. At turn zero the admissible generators come from the
actual arithmetic transports on the terminal desk. Follow the same chain
of refinements and the same ordered tensor operations as the input.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Transport Period

namespace Motion

variable {H : Hall} {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- All embedding returns in the indicated rational basis are transports
of one integral system. -/
def OnDesk (V : EmbeddingReturn H → PointComparison I) (g : GL I ℚ) : Prop :=
  ∃ X : ArithmeticSystem 2 H I, X.Integral ∧
    ∀ q : EmbeddingReturn H, q.move X = read (frame g) ((V q).move 0)

/-- Integrality can be tested at the embedding returns. -/
theorem integral_of_returns (X : ArithmeticSystem 2 H I)
    (h : ∀ q : EmbeddingReturn H, ∃ a, liftTurn a = q.move X) :
    X.Integral := by
  intro s t r
  obtain ⟨q, e⟩ := route_return s t r
  rw [e X]
  exact h q

/-- In the input coordinates the given lifts suffice. -/
theorem onDesk_one (V : EmbeddingReturn H → PointComparison I)
    (h : ∀ q, Ordinary.OriginalTurns (V q))
    (X : ArithmeticSystem 2 H I) (hv : ∀ q : EmbeddingReturn H, q.move X = (V q).move 0) :
    OnDesk V 1 := by
  refine ⟨X, integral_of_returns X ?_, ?_⟩
  · intro q
    rw [hv]
    exact h q 0
  · intro q
    simp [hv, frame, read]

variable {V : EmbeddingReturn H → PointComparison I}
    {W : EmbeddingReturn H → PointComparison J}

theorem OnDesk.dual (h : OnDesk V 1) : OnDesk (fun q => (V q).dual) 1 := by
  obtain ⟨X, hi, hx⟩ := h
  refine ⟨X.dual, Tool.dual.integral hi hi, fun q => ?_⟩
  change glDual (q.move X) = _
  simp [hx, frame, read, PointComparison.move_dual]

theorem OnDesk.tensor (h : OnDesk V 1) (k : OnDesk W 1) :
    OnDesk (fun q => (V q).tensor (W q)) 1 := by
  obtain ⟨X, hi, hx⟩ := h
  obtain ⟨Y, hj, hy⟩ := k
  refine ⟨X.tensor Y, Tool.tensor.integral hi hj, fun q => ?_⟩
  change glTens (q.move X, q.move Y) = _
  simp [hx, hy, frame, read, PointComparison.move_tensor]

theorem OnDesk.sum {g : GL I ℚ} {k : GL J ℚ} (h : OnDesk V g) (l : OnDesk W k) :
    OnDesk (fun q => (V q).sum (W q)) (glSum (g,k)) := by
  obtain ⟨X, hi, hx⟩ := h
  obtain ⟨Y, hj, hy⟩ := l
  refine ⟨X.sum Y, Tool.sum.integral hi hj, fun q => ?_⟩
  have eq := sum_turn g k (V q) (W q) 0
    ((hi.up_trZ q.x q.y q.route).trans (hx q)) ((hj.up_trZ q.x q.y q.route).trans (hy q))
  unfold liftTurn at eq
  rw [map_glSum, hi.up_trZ, hj.up_trZ] at eq
  exact eq

end Motion
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
