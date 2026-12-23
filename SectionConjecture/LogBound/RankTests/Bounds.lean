import SectionConjecture.LogBound.RankTests.Test

/-!
# Averaging the two types of jet estimates

Lemma 17.1. A lower bound only needs the morphism on
the two tapes, whereas the upper bound uses separate splittings
and a bounded left inverse on the marked columns.
-/

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence.PeriodBounds
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open Filter Topology

namespace SectionConjecture.LogBound.RankTests

noncomputable section

/-- Direction of one bound on an actual register reading. -/
inductive Side
  | upper
  | lower

namespace Side

/-- Compare a measured length with a numerical expression. -/
def bounds : Side → ℝ → ℝ → Prop
  | upper, x, z => x ≤ z
  | lower, x, z => z ≤ x

variable {d : Side} {x y z : ℝ}

/-- Keep the direction when weakening an estimate. -/
theorem bounds.trans (h : d.bounds x y) (g : d.bounds y z) : d.bounds x z := by
  cases d
  · exact le_trans h g
  · exact le_trans g h

/-- The same calculation applies to any nonnegative finite weights. -/
theorem bounds.mean {n : ℕ} {w a b : Fin n → ℝ} (hw : ∀ j, 0 ≤ w j)
    (h : ∀ j, d.bounds (a j) (b j)) :
    d.bounds (∑ j, w j * a j) (∑ j, w j * b j) := by
  cases d <;> exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (hw j)

/-- One eventual bound suffices when both limits exist. -/
theorem bounds.limit {α : Type*} {U : Filter α} [U.NeBot] {a b : α → ℝ}
    (ha : Tendsto a U (𝓝 x)) (hb : Tendsto b U (𝓝 y))
    (h : ∀ᶠ q in U, d.bounds (a q) (b q)) : d.bounds x y := by
  cases d
  · exact le_of_tendsto_of_tendsto ha hb h
  · exact le_of_tendsto_of_tendsto hb ha h

open PadCalculus Availability Active
open FlagInterpolation hiding ht Maps
variable [M : World] [Arith M] [BandRules M]
variable {D E : Type} [DecidableEq D] [Fintype D] [DecidableEq E] [Fintype E]
variable {k β : ★ ℝ} {P R : ℕ} {v : E → ℝ} {Y : Case E} {f : Matrix E D (★ ℤ)}

variable {a : ★ Arena} {c : ℕ}

/-- One calculation solely in terms of the column tests,
their lengths before imposing the jets, and the jet ranks. -/
def Checked (d : Side) (R P : ℕ) (m : GridSystem k a c) (β : ★ ℝ)
    (J : Band) (v : E → ℝ) (Y : Case E) (f : Matrix E D (★ ℤ)) (z : ℝ) : Prop :=
  Wide k (OrientationData.margin P) J ∧
  ∃ s : Test k P R v f,
    (match d with
     | upper => s.Frames β Y
     | lower => s.Preserves Y) ∧
    d.bounds (s.net (st (J.right (sLog k))) (length m β)) z

/-- Both conclusions concern the same measured pullback. -/
theorem Checked.sound [FrameIx D] [FrameIx E] {m : GridSystem k a c} {J : Band}
    (h : d.Checked R P m β J v Y f z)
    (g : m.Generic β) (hy : Markers k Y v) (gy : Y.Costs k P) :
    d.bounds (st (size (pull (J.zMap f) ((measure m g).run J Y)))) z := by
  obtain ⟨hw, s, hs, hz⟩ := h
  cases d
  · rw [s.exact_value m g hw hy gy hs]
    exact hz
  · exact le_trans hz (s.lower m g hw hy gy.good hs)

end Side

end
end SectionConjecture.LogBound.RankTests
