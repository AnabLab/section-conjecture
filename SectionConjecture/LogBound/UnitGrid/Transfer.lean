import SectionConjecture.LogBound.UnitGrid.Replica
import SectionConjecture.LogBound.MeasuredFlags.FiniteStage

/-!
# Passing the ordinary grid choices to the simultaneous test

Sections 21 and 23. Apply unit specialization inside a fixed
ordinary existence test. No uniform choice in the internal world
or measurability of the selected units is required.
-/

open Filter Topology MvPolynomial

namespace SectionConjecture.LogBound.UnitGrid

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence.PeriodBounds
open Nonstandard Grid
open scoped Alphabet
open Flags DigitBlocks Active MeasuredFlags
variable {p h d : ℕ} [Fact p.Prime]
variable {u v w : ℕ → ℕ} {c : ℕ} {U : Ultrafilter (Stage u v c)}
variable {hU : Tendsto Stage.world U.toFilter World.good}
variable {b : Diagram h d} [∀ k, Alphabet (b.A k)] [∀ k, Alphabet (b.B k)]
variable {a : ℕ → Registers} [∀ k, Alphabet (a k).A] [∀ k, Alphabet (a k).B]
variable {P : States b.r w u v c} {Q : States a w u v c}
variable {t : ℕ} {z : Charts b P Q U}

private theorem mono {s r : Set ℕ} (hs : s ⊆ r) :
    ∀ᵂ M, ∀ i : ★ ℕ, Stage.test s i → Stage.test r i := by
  eventually M =>
  intro i h
  unfold Stage.test at *
  transfer [h]
  exact hs h

/-- Retain the same rational box, tolerance and target when
passing from the polynomial tests to the actual unit choices. -/
theorem transfer (hU : Tendsto Stage.world U.toFilter World.good)
    {s : Survey} {r : s.Schedule} {g : Calibration r} {A : g.Amplitudes} {δ : ℝ}
    (l : z.Local t (Later p A δ)) : z.Local t (Late A δ) := by
  intro ε hε box r₀ hr
  have e : {i | ∃ f, box.accepts f r₀ ∧ Later p A δ i f ε} ⊆
      {i | ∃ f, box.accepts f r₀ ∧ Late A δ i f ε} := by
    rintro i ⟨f, hf, h⟩
    exact ⟨f, hf, h.late⟩
  filter_upwards [l ε hε box r₀ hr, hU.eventually (mono e)] with q h hq hi
  let : World := q.world
  exact hq q.i (h hi)

end
end SectionConjecture.LogBound.UnitGrid
