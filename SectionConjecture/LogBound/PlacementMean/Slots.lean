import SectionConjecture.LogBound.PlacementMean.Average

/-!
# A single block instruction for all placements

Addendum, Lemma 22.1 (W4). Start with one occupied slot.
Each leaf selects a placement by swapping halves. The common
active factor stays fixed. The depth uses only a numerical bound
on the extra factor and the requested error.
-/

namespace SectionConjecture.LogBound.PlacementMean

noncomputable section

open OAI.NumberTheory.Transcendence.Schanuel
open Circuit CAT

variable {R : Type*} [GateSystem R] {X : R → Type*} [Wires X]
    [∀ A, MetricSpace (X A)] [∀ A, Space (X A)] [IsometricGates X]
    {A B : R}

/-- Address of one slot, independent of the registers. -/
def Slot : ℕ → Type
  | 0 => Unit
  | n+1 => Slot n ⊕ Slot n

/-- The midpoint tree of block placements. -/
def tree : (n : ℕ) → SignalTerms.Tree (Slot n)
  | 0 => .leaf ()
  | n+1 => .mix (substitute (tree n) fun i => .leaf (.inl i))
      (substitute (tree n) fun i => .leaf (.inr i)) halfTime

/-- Move the first slot to the indicated position using block swaps. -/
def gate (B : R) : (n : ℕ) → Slot n → (ampR B n ⇝ ampR B n)
  | 0, _ => idG
  | n+1, .inl i => gate B n i ⨷ idG
  | n+1, .inr i => (gate B n i ⨷ idG) ⨟ swapG

/-- The only input to the whole placement calculation. -/
def first (o y : X B) : (n : ℕ) → X (ampR B n)
  | 0 => y
  | n+1 => first o y n ⊠ amp o n

variable (o y : X B)

/-- All placements come from the same input. -/
theorem read (n : ℕ) :
    (tree n).value (fun i => run (gate B n i) (first o y n)) = average o y n := by
  induction n with
  | zero =>
    rw [single]
    exact run_id _
  | succ n ih =>
    rw [tree, SignalTerms.Tree.value, blocks, blocks, step, ← ih]
    congr 1
    · apply carry _ (isometry_pack_right _) _
      intro i
      dsimp only [SignalTerms.Tree.value]
      rw [gate, first, run_par, run_id]
    · apply carry _ (isometry_pack_left _) _
      intro i
      dsimp only [SignalTerms.Tree.value]
      rw [gate, first, run_seq, run_par, run_id, run_swap]

/-- The position of the active factor is independent of every branch. -/
theorem fixed (x : X A) (n : ℕ) :
    (tree n).value (fun i => run (idG ⨷ gate B n i) (x ⊠ first o y n)) =
      x ⊠ average o y n := by
  rw [← read]
  apply carry _ (isometry_pack_left _) _
  intro i
  rw [run_par, run_id]

/-- A placement depth valid for every active input, register
and realization with the same normalized bound. -/
theorem estimate (x : X A) {n : ℕ} {C δ L : ℝ} (hδ : 0 < δ) (hL : 0 < L)
    (hn : C ^ 2 / 2 ^ n ≤ δ ^ 2) (h : Balanced o y) (hy : dist y o ≤ L * C) :
    dist ((tree n).value (fun i => run (idG ⨷ gate B n i) (x ⊠ first o y n)))
      (x ⊠ amp o n) ≤ L * δ := by
  apply le_of_sq_le_sq _ (mul_pos hL hδ).le
  rw [fixed, dist_pack_left, square o y h n, mul_pow]
  refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ dist_nonneg hy 2)
    (by positivity : 0 ≤ (2:ℝ) ^ n)).trans ?_
  rw [mul_pow, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hn (sq_nonneg _)

end
end SectionConjecture.LogBound.PlacementMean
