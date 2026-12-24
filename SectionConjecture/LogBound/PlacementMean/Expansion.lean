import SectionConjecture.LogBound.PlacementMean.Slots

/-!
# Removing a second factor by block gates

Addendum, Lemma 22.1 (W3)–(W4). Starting with a doubled
presentation of a template, pad its one initial product at the
origin. Replace its leaves by the extended gate followed by a
placement. The remaining operations are ordinary geodesics.
-/

namespace SectionConjecture.LogBound.PlacementMean

noncomputable section

open OAI.NumberTheory.Transcendence.Schanuel
open Circuit CAT

variable {R : Type*} [GateSystem R] {X : R → Type*} [Wires X]
    [∀ A, MetricSpace (X A)] [∀ A, Space (X A)] [IsometricGates X]
    {A B : R}

/-- Adjoin empty slots on the right of the extra factor. -/
def pad (o : X B) (z : X (A ◇ B)) : (n : ℕ) → X (A ◇ ampR B n)
  | 0 => z
  | n+1 => run assocG (pad o z n ⊠ amp o n)

/-- Extend the original doubled gate by identity on every new slot. -/
def extend (g : A ◇ B ⇝ A ◇ B) :
    (n : ℕ) → (A ◇ ampR B n ⇝ A ◇ ampR B n)
  | 0 => g
  | n+1 => invG assocG ⨟ (extend g n ⨷ idG) ⨟ assocG

variable (o : X B)

omit [∀ A, MetricSpace (X A)] [∀ A, Space (X A)] [IsometricGates X] in
/-- The active factor is untouched by padding. -/
theorem pad_pack (x : X A) (y : X B) (n : ℕ) :
    pad o (x ⊠ y) n = x ⊠ first o y n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pad, ih, run_assoc, first]

omit [∀ A, Space (X A)] in
/-- This padding is an isometry even on arbitrary doubled inputs. -/
theorem preserves (n : ℕ) : Isometry (fun z : X (A ◇ B) => pad o z n) := by
  apply Isometry.of_dist_eq
  intro x y
  induction n with
  | zero => rfl
  | succ n ih => rw [pad, pad, dist_run, dist_pack_right, ih]

omit [∀ A, MetricSpace (X A)] [∀ A, Space (X A)] [IsometricGates X] in
/-- Extend each gate on the doubled register independently of the input. -/
theorem move (g : A ◇ B ⇝ A ◇ B) (z : X (A ◇ B)) (n : ℕ) :
    run (extend g n) (pad o z n) = pad o (run g z) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [extend, pad, run_seq, run_seq, run_inv, run_par, run_id, ih, pad]

variable {α : Type} (g : α → (A ◇ B ⇝ A ◇ B)) (z : X (A ◇ B))

/-- All expanded leaves are endomorphisms of the same initial product. -/
def leaf (n : ℕ) (i : Slot n × α) : A ◇ ampR B n ⇝ A ◇ ampR B n :=
  extend (g i.2) n ⨟ (idG ⨷ gate B n i.1)

/-- The expression on the expanded register realizes the average
when the initial doubled expression has value `x ⊠ y`. -/
theorem expanded (T : SignalTerms.Tree α) (x : X A) (y : X B)
    (h : T.value (fun a => run (g a) z) = x ⊠ y) (n : ℕ) :
    (product (tree n) T).value (fun i => run (leaf g n i) (pad o z n)) =
      x ⊠ average o y n := by
  rw [product, blocks, ← fixed o y]
  congr 1
  funext i
  rw [blocks, ← pad_pack, ← h]
  apply carry _ ((isometry_run _).comp (preserves o n)) _
  intro a
  dsimp only [SignalTerms.Tree.value, Function.comp_apply, leaf]
  rw [run_seq, move]

/-- One tree of block gates with its explicit approximation error. -/
theorem squared (T : SignalTerms.Tree α) (x : X A) (y : X B)
    (h : T.value (fun a => run (g a) z) = x ⊠ y) (hb : Balanced o y) (n : ℕ) :
    dist ((product (tree n) T).value (fun i => run (leaf g n i) (pad o z n)))
      (x ⊠ amp o n) ^ 2 = dist y o ^ 2 / 2 ^ n := by
  rw [expanded o g z T x y h, dist_pack_left, square _ _ hb]

end
end SectionConjecture.LogBound.PlacementMean
