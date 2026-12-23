import SectionConjecture.LogBound.ScalarCopy.Internal
import SectionConjecture.LogBound.MeasuredFlags.States

/-!
# Bounding both register orders at once

Sections 14–16. Count the extra columns once and the shared
columns twice. The constant in the order estimate is independent
of the number of markings used in a mean.
-/

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence.PeriodBounds
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open Filter Topology

namespace SectionConjecture.LogBound.ScalarCopy

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds Groups
open DigitWindows Shear Register

variable {A B : ℕ → Type} [∀ j, AddCommGroup (A j)] [∀ j, AddCommGroup (B j)]
variable {f : ∀ j, B j →+ A j} {I J : FI}

namespace Labels

/-- The exponent for both lists, including both scalar copies. -/
def exponent (I J : FI) (b : ℕ) : ℕ :=
  b * (Nat.card I.α + Nat.card J.α + Nat.card J.α)

variable (p : Labels f I J)

/-- Exact cardinality including empty coordinate sets and length zero. -/
theorem orders (j : ℕ) :
    Nat.card (A j) * Nat.card (B j) = 2 ^ exponent I J (p.region j).len := by
  rw [Nat.card_congr (p.left j).toEquiv, Nat.card_congr (p.right j).toEquiv]
  change Nat.card ((I.α ⊕ J.α) → ZMod (2 ^ (p.region j).len)) *
    Nat.card (J.α → ZMod (2 ^ (p.region j).len)) = _
  rw [Nat.card_fun, Nat.card_fun, Nat.card_sum,
    Nat.card_eq_fintype_card (α := ZMod _), ZMod.card, ← pow_add, ← pow_mul]
  rfl

/-- A bound on digit length alone suffices for the metric estimate. -/
theorem bound {j b w : ℕ} (h : 2 ^ (p.region j).len ≤ w ^ b) :
    Nat.card (A j) * Nat.card (B j) ≤ w ^ exponent I J b := by
  rw [p.orders]
  unfold exponent
  rw [pow_mul, pow_mul]
  exact Nat.pow_le_pow_left h _

end Labels

end
end SectionConjecture.LogBound.ScalarCopy
