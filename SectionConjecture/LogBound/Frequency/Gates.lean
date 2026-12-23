import SectionConjecture.LogBound.Frequency.Ranges

/-!
# Commuting the last gates with the two fill projections

Lemma 22.2 (`lem:pivot`), equations (22.1) and (22.3).
On the passive register a gate may vary between frequencies.
The only condition used is that it preserves each frequency.
-/

open Matrix

namespace SectionConjecture.LogBound.Frequency

noncomputable section

open OAI.NumberTheory.Transcendence
open Schanuel Schanuel.Presentation Schanuel.Window Filter
open scoped Kronecker

variable {ι : Type} {P : ℕ} [NeZero P] (p : Fin P)
  (m : ι → ℕ) [∀ i, NeZero (m i)]

variable (X : Presentation.Frame ι)

/-- Keep every coordinate at or beyond a given frequency. -/
def fromIndex {N : ℕ} (Y : Type) [DecidableEq Y] (k : ℕ) :
    Matrix (Fin N × Y) (Fin N × Y) ℂ :=
  diagonal fun a => if k ≤ a.1.val then 1 else 0

private theorem kron {N : ℕ} (Y : Type) [DecidableEq Y] (k : ℕ) :
    diagonal (fun a : Fin N => if k ≤ a.val then (1 : ℂ) else 0) ⊗ₖ
      (1 : Matrix Y Y ℂ) = fromIndex Y k := by
  rw [show (1 : Matrix Y Y ℂ) = diagonal (fun _ => (1 : ℂ)) from rfl,
    diagonal_kronecker_diagonal]
  simp only [mul_one, fromIndex]

/-- Right fill, including the present. -/
theorem right_fill (i : ι) :
    (split p m X).nonpast i = fromIndex (X i) (p.val * m i) := by
  rw [nonpast, suffix, kron]

/-- Left fill, excluding the present. -/
theorem left_fill (i : ι) :
    (split p m X).future i = fromIndex (X i) (p.val * m i + m i) := by
  rw [future, include_eq, project, nonpast, conjTranspose_kronecker,
    conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul, ← kron, ← later]
  ext ⟨a,x⟩ ⟨b,y⟩
  exact (sub_mul _ _ _).symm

variable {N : ℕ} {Y : Type}

/-- The last gate keeps each frequency, allowing arbitrary passive entries. -/
def Preserves (L : Matrix (Fin N × Y) (Fin N × Y) ℂ) : Prop :=
  ∀ a b, a.1 ≠ b.1 → L a b = 0

/-- In particular every gate tensored with the identity on frequencies works. -/
theorem passive (L : Matrix Y Y ℂ) :
    Preserves ((1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ L) := by
  intro a b h
  simp only [kroneckerMap_apply, one_apply, ite_eq_right h, zero_mul]

/-- Moving the cutoff past a gate is exact, for any endpoint. -/
theorem Preserves.comm [Fintype Y] [DecidableEq Y]
    {L : Matrix (Fin N × Y) (Fin N × Y) ℂ} (h : Preserves L) (k : ℕ) :
    fromIndex Y k * L = L * fromIndex Y k := by
  ext a b
  rw [fromIndex, diagonal_mul, mul_diagonal]
  by_cases e : a.1 = b.1
  · rw [e, mul_comm]
  · rw [h a b e, mul_zero, zero_mul]

/-- Both intertwining equations for (22.3) on the whole family of windows. -/
theorem align (i : ι)
    {L K : Matrix ((belt P m) i × X i) ((belt P m) i × X i) ℂ}
    (hL : Preserves L) (hK : Preserves K) :
    (split p m X).future i * L = L * (split p m X).future i ∧
      (split p m X).nonpast i * K = K * (split p m X).nonpast i := by
  rw [left_fill, right_fill]
  exact ⟨hL.comm _, hK.comm _⟩

end
end SectionConjecture.LogBound.Frequency
