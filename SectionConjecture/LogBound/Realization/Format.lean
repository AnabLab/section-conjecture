import SectionConjecture.LogBound.DigitBlocks.Capacity
import SectionConjecture.LogBound.ScalarCopy.Depth

/-!
# Fixed sizes of the two lists

Sections 16 and 23.1 and Theorem 19.1 (`thm:pair5`). Keep the
ordinary column sets and the two widths fixed before choosing the
reading time and tolerance. Pass from these to both constants in
`Counterexample.joint`. The number of ancillary slots used to realize
a reading does not enter these constants.
-/

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence.PeriodBounds
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open Filter Topology

namespace SectionConjecture.LogBound.Realization

noncomputable section

open OAI.NumberTheory.Transcendence.Groups
open DigitBlocks ScalarCopy

/-- One unreplicated list. Extra columns are those of A alone.
The scalar sublist occurs in both A and B. -/
structure FixedList where
  extra : FI
  shared : FI
  width : ℝ

namespace FixedList

variable (F : FixedList)

/-- Exponent for one column at the square-root scale. -/
def power : ℕ := Fits.power F.width

/-- Exponent for the product of the orders before the two real copies. -/
def exponent : ℕ := Labels.exponent F.extra F.shared F.power

variable {u w : ℕ → ℕ} {l : Filter ℕ} {h d s : ℕ}
variable {P : ℕ → Coefficients h d}
variable {b : Labels (fun j => ((P (w j)).presentation s (origin h d)).registers.f)
  F.extra F.shared}

/-- Bound the order of the register containing the polynomial
presentation, using only the common labels. -/
theorem order_le
    (fit : Fits b.region u l F.width) (sq : ∀ᶠ j in l, u j = w j ^ 2)
    (hw : Tendsto w l atTop) :
    ∀ᶠ j in l, Nat.card (P (w j)).A ≤ w j ^ F.exponent := by
  have hd := b.depth_of_fits fit sq (hw.eventually_ge_atTop 1)
  filter_upwards [hd] with j hj
  let : Finite (Flags.Scalar (P (w j)).C (P (w j)).X (P (w j)).O) :=
    Finite.of_injective _ (b.right j).injective
  exact (Nat.le_mul_of_pos_right _ (Nat.card_pos (α :=
    Flags.Scalar (P (w j)).C (P (w j)).X (P (w j)).O))).trans (b.bound hj)

/-- The number of intervals minus one in the notation of `Diagram.s`.
It depends only on the common list and the translation exponent. -/
def levels (ε : ℝ) : ℕ := Even.budget (F.exponent / 2) ε

/-- Simultaneous width estimate for the actual coefficient filtration,
at every request for which a short translation is needed. -/
theorem short
    {ε : ℝ} (hε : 0 < ε) (fit : Fits b.region u l F.width)
    (sq : ∀ᶠ j in l, u j = w j ^ 2) (hw : Tendsto w l atTop) :
    ∀ᶠ j in l, ∀ ν : Request h d, ∀ i,
      ((P (w j)).layout (F.levels ε) ν).display.width i ≤
        ⌊ε * Real.logb 2 (u j)⌋₊ := by
  have hu := tendsto_atTop_mono' l
    (show ∀ᶠ j in l, w j ≤ u j from sq.mono fun j he =>
      he.symm ▸ Nat.le_self_pow (by decide : 2 ≠ 0) (w j)) hw
  refine Coefficients.short P ?_ hε hu sq (F.order_le (P := P) (b := b) fit sq hw)
  exact Eventually.of_forall fun j => Finite.of_injective _ (b.left j).injective

end FixedList

/-- The two fixed lists of columns and band widths. -/
structure Bands where
  common : FixedList
  arc : FixedList

namespace Bands

variable (F : Bands) {ε : ℝ} {u w : ℕ → ℕ} {l : Filter ℕ}
variable {h d : ℕ} {P : ℕ → Coefficients h d} {a : ℕ → Flags.Registers}

/-- One order exponent for all the ordinary references on both lists. -/
def exponent : ℕ := max F.common.exponent F.arc.exponent

/-- The diagram at every label, with the number of intervals already
fixed. Neither the schedule nor the marking enters this number. -/
def diagram (ε : ℝ) (P : ℕ → Coefficients h d) : Diagram h d :=
  Coefficients.diagram P (F.common.levels ε)

/-- Joint order and short translation estimates at the same arithmetic
indices. The widths are in log u units and the orders are in powers
of w. There is no asymptotic condition on an auxiliary register. -/
theorem bounds
    (b : Labels (fun j => ((F.diagram ε P).r (w j)).f) F.common.extra F.common.shared)
    (e : Labels (fun j => (a (w j)).f) F.arc.extra F.arc.shared)
    (hε : 0 < ε) (hb : Fits b.region u l F.common.width) (he : Fits e.region u l F.arc.width)
    (sq : ∀ᶠ j in l, u j = w j ^ 2) (hw : Tendsto w l atTop) :
    b.Depth w l F.common.power ∧ e.Depth w l F.arc.power ∧
      MeasuredFlags.Orders (F.diagram ε P).A (F.diagram ε P).B w l F.exponent ∧
      MeasuredFlags.Orders (fun k => (a k).A) (fun k => (a k).B) w l F.exponent ∧
      ∀ᶠ j in l, ∀ ν : Request h d, ∀ i,
        ((P (w j)).layout (F.common.levels ε) ν).display.width i ≤
          ⌊ε * Real.logb 2 (u j)⌋₊ := by
  have hp := hw.eventually_ge_atTop 1
  have h₁ := b.depth_of_fits hb sq hp
  have h₂ := e.depth_of_fits he sq hp
  refine ⟨h₁, h₂, ?_, ?_, F.common.short (P := P) (b := b) hε hb sq hw⟩
  · filter_upwards [h₁, hp] with j hj hk
    exact (b.bound hj).trans (Nat.pow_le_pow_right hk (le_max_left _ _))
  · filter_upwards [h₂, hp] with j hj hk
    exact (e.bound hj).trans (Nat.pow_le_pow_right hk (le_max_right _ _))

end Bands

end
end SectionConjecture.LogBound.Realization
