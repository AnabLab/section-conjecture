import SectionConjecture.LogBound.Flags.Windows
import SectionConjecture.LogBound.PhaseTests.Averages

/-!
# The mean over markings and windows

Equation (21.4) (`eq:mean5`) and the use in §23.8. Work at a fixed
cloud limit. A row can label a lift and marking together. Apply the
same isometry to the window and the comparison points if needed.
-/

open Filter Topology MeasureTheory UnitAddTorus

namespace SectionConjecture.LogBound.Flags.PhaseTests

noncomputable section

/-- One calculation at a successful replica. The phases include the
initial angle. No independence between different rows is required.
The two arrays are compared on the same register in each row. -/
structure Windows (d n : ℕ) where
  rows : ℕ
  count : ℕ
  rows_pos : 0 < rows
  count_pos : 0 < count
  index : Fin n ≃ Fin rows × Fin count
  X : Fin rows → Type
  Y : Fin rows → Fin count → Type
  [arrayMetric : ∀ j, PseudoMetricSpace (X j)]
  [windowMetric : ∀ j i, PseudoMetricSpace (Y j i)]
  actual : ∀ j, UnitAddTorus (Fin d) → X j
  disk : ∀ j, UnitAddTorus (Fin d) → X j
  window : ∀ j i, X j → Y j i
  centre : ∀ j i, Y j i
  target : ∀ j i, Y j i
  continuous_actual : ∀ j, Continuous (actual j)
  continuous_disk : ∀ j, Continuous (disk j)
  continuous_window : ∀ j i, Continuous (window j i)
  contract : ∀ j a b, meanSq (fun i => dist (window j i a) (window j i b)) ≤ dist a b ^ 2

attribute [instance] Windows.arrayMetric Windows.windowMetric

namespace Windows

variable {d n : ℕ} (W : Windows d n)

/-- Boundary error after the sampled-array identity of Lemma 21.3. -/
def boundary (w : UnitAddTorus (Fin d)) (j : Fin W.rows) :=
  dist (W.actual j w) (W.disk j w)

/-- Error of recovery of the disk centre in one row. -/
def inner (j : Fin W.rows) (w : UnitAddTorus (Fin d)) (i : Fin W.count) :=
  dist (W.window j i (W.disk j w)) (W.centre j i)

/-- Endpoint error in the order used for the readings. -/
def error (w : UnitAddTorus (Fin d)) (a : Fin n) :=
  let j := (W.index a).1
  let i := (W.index a).2
  dist (W.window j i (W.actual j w)) (W.target j i)

/-- Equation (21.4) (`eq:mean5`), addendum Lemma 19. Use (21.2)
before summing over rows and use Minkowski over phases, rows and
windows together. The recovery allowance `o` includes the inner
oscillation and the error of innovation. -/
theorem recovery {b o c : ℝ} (hb : 0 ≤ b) (ho : 0 ≤ o) (hc : 0 ≤ c)
    (first : (∫ w, meanSq (W.boundary w) ∂law d) ≤ b ^ 2)
    (second : ∀ j, (∫ w, meanSq (W.inner j w) ∂law d) ≤ o ^ 2)
    (third : ∀ j i, dist (W.centre j i) (W.target j i) ≤ c) :
    (∫ w, meanSq (W.error w) ∂law d) ≤ (b + o + c) ^ 2 := by
  sorry

end Windows
end

end SectionConjecture.LogBound.Flags.PhaseTests
