import SectionConjecture.LogBound.PointRoots.Slots

/-!
# Combining ordinary and endpoint coordinates

Trperiod 981–1009. The other coordinates may depend on the
moving endpoint. Keep their own displacement series when joining
the two parts of the point.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PointArc

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith
open PointRoots
open scoped Classical

variable {I J L M K : Type} [Field K] [CharZero K] [Fintype L] [Fintype M]
  {N : ℕ} [NeZero N] {v : Option Nat.Primes}
  {σ : K →+* completedAt v} {z : L → completedAt v} {e : L → ℕ+} {g : L → ℝ}
  {z' : M → completedAt v} {e' : M → ℕ+} {g' : M → ℝ}

/-- Combine point samples on the same physical slots and the same embedding. -/
def join (a : Sample I N σ z e g) (b : Sample J N σ z e g) : Sample (I ⊕ J) N σ z e g where
  P := Sum.elim a.P b.P
  nonzero := Sum.rec a.nonzero b.nonzero
  f := Sum.elim a.f b.f
  based := Sum.rec a.based b.based
  bill := Sum.rec a.bill b.bill
  strict := a.strict

omit [NeZero N] [CharZero K] in
theorem join_values (a : Sample I N σ z e g) (b : Sample J N σ z e g) :
    (join a b).value = Sum.elim a.value b.value := by
  funext i
  cases i <;> rfl

theorem join_roots (a : Sample I N σ z e g) (b : Sample J N σ z e g)
    (τ : completedAt v →+* ℂ) :
    (join a b).roots τ = Sum.elim (a.roots τ) (b.roots τ) := by
  funext i
  cases i <;> rfl

omit [NeZero N] [CharZero K] in
theorem join_free {a : Sample I N σ z e g} {b : Sample J N σ z e g} {x : L}
    (ha : ∀ i, a.f i ∈ ScalarGates.freeOf x) (hb : ∀ i, b.f i ∈ ScalarGates.freeOf x) :
    ∀ i, (join a b).f i ∈ ScalarGates.freeOf x := by
  rintro (i | i)
  · exact ha i
  · exact hb i

omit [NeZero N] [CharZero K] in
theorem join_match {a : Sample I N σ z e g} {b : Sample J N σ z e g}
    {a' : Sample I N σ z' e' g'} {b' : Sample J N σ z' e' g'}
    (ha : a.value = a'.value) (hb : b.value = b'.value) :
    (join a b).value = (join a' b').value := by
  rw [join_values, join_values, ha, hb]

end
end SectionConjecture.LogBound.PointArc
