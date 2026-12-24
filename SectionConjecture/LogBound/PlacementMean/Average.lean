import SectionConjecture.LogBound.PlacementMean.Substitution

/-!
# The error of a centered placement average

Addendum, Lemma 22.1 (W4). Use exactly `2^n` slots so that all
averaging operations are midpoints, as in [S, Pairing.Extension].
The squared error needs a centered displacement. We retain the
pairing term of [S, Circuit.Center] until that hypothesis is used.
-/

namespace SectionConjecture.LogBound.PlacementMean

noncomputable section

open OAI.NumberTheory.Transcendence.Schanuel
open Circuit CAT

variable {R : Type*} [GateSystem R] {X : R → Type*} [Wires X]
    [∀ A, MetricSpace (X A)] [∀ A, Space (X A)] [IsometricGates X]
    {A B : R}

variable (o y : X B)

/-- At depth `n`, each slot carries a fraction `2⁻ⁿ` of the change. -/
def average (n : ℕ) : X (ampR B n) :=
  amp (chord o y (halfTime ^ n)) n

omit [IsometricGates X] in
/-- One slot has the unaltered auxiliary factor. -/
theorem single : average o y 0 = y := by
  rw [average, pow_zero, chord_one]
  rfl

/-- Fold the two halves of the placement list. In each half one
block is occupied and the other is left at the origin. -/
theorem step (n : ℕ) :
    average o y (n+1) =
      chord (average o y n ⊠ amp o n) (amp o n ⊠ average o y n) halfTime := by
  rw [chord_pack', chord_halfTime_symm (average ..), average, average, pow_succ,
    ← chord_chord_tip, amp, amp_chord]

/-- The additive squared-distance rule is used only for this
balanced pair. No centering of the active factor is needed. -/
theorem square (h : Balanced o y) (n : ℕ) :
    dist (average o y n) (amp o n) ^ 2 = dist y o ^ 2 / 2 ^ n := by
  let t := halfTime ^ n
  have k : Balanced (chord o y t) o := by
    simpa only [chord_same] using (Balanced.refl o).chord h.symm t
  rw [average, sq_amp, k.pairing_zero, mul_zero, add_zero, dist_chord_left, dist_comm o y]
  rw [Set.Icc.coe_pow, coe_halfTime, div_pow, one_pow]
  field_simp

/-- Take `n` once for the upper bound on the normalized size of
the extra factor, without choosing a place or a marking. -/
theorem depth (C : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n : ℕ, C ^ 2 / 2 ^ n ≤ δ ^ 2 := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (C ^ 2 / δ ^ 2) (by norm_num : (1:ℝ) < 2)
  exact ⟨n, (div_le_iff₀ (by positivity)).mpr (by
    rw [mul_comm]
    exact (div_lt_iff₀ (by positivity : 0 < δ ^ 2)).mp hn |>.le)⟩

end
end SectionConjecture.LogBound.PlacementMean
