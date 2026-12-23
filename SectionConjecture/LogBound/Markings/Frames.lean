import Mathlib.Data.Matrix.Block

/-!
# Changes of frame on a truncated path

Lemma 20.1(1) (`lem:camaps`) and addendum Lemma 32 (`lem:frames`).
The input and output dimensions may change at every step. No
invertibility of a step, or relation between a forward matrix and the
reverse matrix, is used. Only the changes of frame are invertible.
-/

open Matrix

namespace SectionConjecture.LogBound.Markings.Frames

variable {R : Type*} [Ring R]

section
variable {X Y Z H : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype H]
  [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

/-- Change the two frames of a rectangular transport step. -/
def change (B : (Matrix X X R)ˣ) (C : (Matrix Y Y R)ˣ) (F : Matrix Y X R) :=
  C.val * F * B.inv

omit [DecidableEq Z] in
/-- The middle operator is unchanged in the mode coordinates. -/
theorem step (B : (Matrix X X R)ˣ) (C : (Matrix Y Y R)ˣ)
    (F : Matrix H X R) (Θ : Matrix Z H R) (G : Matrix Y Z R) :
    (C.val * G) * Θ * (F * B.inv) = change B C (G * Θ * F) := by
  simp only [change, Matrix.mul_assoc]

theorem compose (B : (Matrix X X R)ˣ) (C : (Matrix Y Y R)ˣ) (D : (Matrix Z Z R)ˣ)
    (F : Matrix Y X R) (G : Matrix Z Y R) :
    change C D G * change B C F = change B D (G * F) := by
  unfold change
  simp only [Matrix.mul_assoc, ← Matrix.mul_assoc C.inv C.val, C.inv_val, Matrix.one_mul]

end

section
variable {I : ℕ → Type*} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]

/-- Truncated transport along a finite prefix of a path. -/
def path (F : ∀ i, Matrix (I (i+1)) (I i) R) : ∀ j, Matrix (I j) (I 0) R
  | 0 => 1
  | j+1 => F j * path F j

/-- All the internal changes of frame cancel, including the ones at
the inserted section of the loop. -/
theorem telescope (B : ∀ i, (Matrix (I i) (I i) R)ˣ)
    (F : ∀ i, Matrix (I (i+1)) (I i) R) (j : ℕ) :
    path (I := I) (fun i => change (B i) (B (i+1)) (F i)) j =
      change (B 0) (B j) (path F j) := by
  induction j with
  | zero => simp only [path, change, Matrix.mul_one, (B 0).val_inv]
  | succ i ih => rw [path, path, ih, compose]

end

section
variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Apply the same change of labels on the two copies. -/
def twice (B : (Matrix X X R)ˣ) : (Matrix (X ⊕ X) (X ⊕ X) R)ˣ where
  val := fromBlocks B.val 0 0 B.val
  inv := fromBlocks B.inv 0 0 B.inv
  val_inv := by simp [fromBlocks_multiply]
  inv_val := by simp [fromBlocks_multiply]

theorem blocks (B : (Matrix X X R)ˣ) (a b c d : Matrix X X R) :
    change (twice B) (twice B) (fromBlocks a b c d) =
      fromBlocks (change B B a) (change B B b) (change B B c) (change B B d) := by
  simp [change, twice, fromBlocks_multiply]

/-- The doubled matrix of §20. The last factor just permutes the two
copies with a sign. -/
def doubled (A C : Matrix X X R) : Matrix (X ⊕ X) (X ⊕ X) R :=
  fromBlocks 1 A 0 1 * fromBlocks 1 0 (-C) 1 * fromBlocks 1 A 0 1 * fromBlocks 0 (-1) 1 0

/-- Both directions of the loop have the same base frame. -/
theorem conjugate (B : (Matrix X X R)ˣ) (A C : Matrix X X R) :
    doubled (change B B A) (change B B C) = change (twice B) (twice B) (doubled A C) := by
  have hz : change B B 0 = 0 := by simp [change]
  have ho : change B B 1 = 1 := by simp [change]
  have hn (x : Matrix X X R) : change B B (-x) = -change B B x := by simp [change]
  unfold doubled
  rw [← compose (twice B) (twice B) (twice B), ← compose (twice B) (twice B) (twice B),
    ← compose (twice B) (twice B) (twice B), blocks, blocks, blocks, hz, ho, hn, hn, ho]

end

/-- A shared right-hand identification disappears from the final
permutation, addendum Proposition 33(d) (`prop:cyclic`). -/
theorem cancel {X Y Z : Type*} (a b : X ≃ Y) (g : X ≃ Z) :
    (g.symm.trans b).symm.trans (g.symm.trans a) = b.symm.trans a := by
  ext
  simp

end SectionConjecture.LogBound.Markings.Frames
