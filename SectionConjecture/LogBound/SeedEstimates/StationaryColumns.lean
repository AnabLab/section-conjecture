import SectionConjecture.LogBound.SeedEstimates.ScalarColumns
import SectionConjecture.LogBound.SeedEstimates.ScalarPairings

/-!
# Stationary lines of the full scalar register

Trmark 53–64 and trcal 104–138. Keep the coordinates in the order
of the arithmetic register. Use the same data at repeated columns
when the two copies are synchronized.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates

noncomputable section

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter
open Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter DigitWindows
open CircleSeed MarkedWires Grid Groups JointPlan
open scoped Grid Alphabet

namespace ScalarColumns

/-- The fixed column ordering before imposing any equations. -/
def lines (Z : Systems) : ScalarColumns Z where
  B := (ActiveRegister.scalar Z).α
  I _ := FI.of Unit
  order := {
    toFun := fun x => x.1
    invFun := fun x => ⟨x, ()⟩
    left_inv := fun ⟨_, ()⟩ => rfl
    right_inv := fun _ => rfl }

/-- A table on the long register also serves the second occurrence of
each shared column. This duplicates entries in the preserved order. -/
def repeated {Z : Systems} {T : Type} (f : (Z.duplicate.α ⊕ Z.equations.α) ⊕
    Z.shape.shared.α → T) : (ActiveRegister.scalar Z).α → T
  | .inl i => f i
  | .inr j => f (.inr j)

theorem same_entry {Z : Systems} {T : Type} (f : (Z.duplicate.α ⊕ Z.equations.α) ⊕
    Z.shape.shared.α → T) (j : Z.shape.shared.α) :
    repeated (Z := Z) f (.inr j) = repeated (Z := Z) f (.inl (.inr j)) := rfl


section Page

variable {Z : Systems} {K : Region} {R : (ActiveRegister.scalar Z).α → ℕ → Type}

/-- Each scalar column has a separate position on the page. On the
short side use the same long-side source, grade and identification.
This is before the change of markers on the dormant side. -/
def lineBlocks (grade : ∀ j, R (.inl j) K.len) :
    (ActiveRegister.scalar Z).α → SamplePages.Block (fun _ => Unit) R Unit K :=
  repeated (Z := Z) fun j => .seed (.inl j) (grade j) (.refl _)

/-- The two readings share the arithmetic feed itself. -/
theorem shared_feed (grade : ∀ j, R (.inl j) K.len) (j : Z.shape.shared.α) :
    (lineBlocks (Z := Z) (K := K) grade (.inr j)).feed =
      (lineBlocks (Z := Z) (K := K) grade (.inl (.inr j))).feed := rfl

end Page

variable {A : Type} [Finite A] (Z : A → Systems)

/-- The grid allowance includes both copies of the shared lines. -/
theorem line_rank (a : A) :
    (formats (fun a => lines (Z a))).rankBound a =
      Fintype.card (ActiveRegister.scalar (Z a)).α := by
  change (∑ _ : (ActiveRegister.scalar (Z a)).α, Nat.card Unit) = _
  simp

end ScalarColumns
end
end SectionConjecture.LogBound.SeedEstimates
