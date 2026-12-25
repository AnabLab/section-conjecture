import SectionConjecture.LogBound.GatedTrees.Links
import SectionConjecture.LogBound.SignalTerms.Rows

/-!
# One pair of programs fixed in signal units

Lemmas 22.1–22.2 (`lem:compile5`, `lem:pivot`). A pair of
geodesic trees, an identity letter, and the numerical choices
in the approximation lemma determine the pivot weight and a
common strip bound, before specifying either gate family.
-/

namespace SectionConjecture.LogBound.GatedTrees

noncomputable section

open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation Schanuel.Pairing Schanuel.ShiftedLattice
open OAI.Analysis
open SignalTerms Volume
open WireDecay (Bound)

variable {α : Type} {R C K H ζ : ℝ} {N : ℕ}

variable {hC : 0 < C}

/-- Two promised geodesic expressions sharing a single signal budget.
The bound `N` counts nodes in a tree of block gates. -/
structure Pair (α : Type) (hC : 0 < C) (K ζ : ℝ) where
  o : α
  tree : Bool → SignalTerms.Tree α
  N : ℕ
  cost : ∀ j, (tree j).cost ≤ N
  b : Budget (law hC K) N ζ

namespace Pair

variable (B : Pair α hC K ζ)

/-- Raw expression at one place. -/
def term (R : ℝ) (j : Bool) : Term α :=
  (B.tree j).term B.o B.b.H B.b.δ R

/-- Raw half-width of the final strip at one place. -/
def radius (R : ℝ) (j : Bool) : ℝ :=
  R * (B.tree j).width B.b.H B.b.δ

/-- Common bound, independent of scales, gates and markings. -/
def width : ℝ := max (B.radius 1 false) (B.radius 1 true)

/-- Both raw strips satisfy the same signal bound. -/
theorem cap (hR : 0 < R) (j : Bool) : B.radius R j ≤ R * B.width := by
  have h : B.radius 1 j ≤ B.width := by
    cases j
    · exact le_max_left ..
    · exact le_max_right ..
  rw [radius, one_mul] at h
  exact mul_le_mul_of_nonneg_left h hR.le

/-- Both terms admit the required common origin as clipping letter. -/
theorem sealed (hR : 0 < R) (j : Bool) :
    Term.Sealed B.o (B.radius R j) (B.term R j) :=
  (B.tree j).sealed _ B.b.cutoff.le B.b.step hR

/-- Identity of the row normalization at any two positive scales. -/
theorem same {S : ℝ} (P : ℝ) (hR : 0 < R) (hS : 0 < S) :
    Output.Family.weight (B.term R false) (B.term R true) P =
      Output.Family.weight (B.term S false) (B.term S true) P :=
  (weight_signal _ _ _ _ _ P hR).trans (weight_signal _ _ _ _ _ P hS).symm

/-- The same pair with the two trees exchanged, for the backward order. -/
def flip : Pair α hC K ζ where
  o := B.o
  tree := B.tree ∘ not
  N := B.N
  cost j := B.cost (!j)
  b := B.b

/-- The flipped pair reads the other tree. -/
@[simp]
theorem flip_term (R : ℝ) (e : Bool) : B.flip.term R e = B.term R (!e) := rfl

/-- The flipped pair has the other strip. -/
@[simp]
theorem flip_radius (R : ℝ) (e : Bool) : B.flip.radius R e = B.radius R (!e) := rfl

/-- Flipping keeps the common bound. -/
@[simp]
theorem flip_width : B.flip.width = B.width :=
  max_comm _ _

end Pair

end
end SectionConjecture.LogBound.GatedTrees
