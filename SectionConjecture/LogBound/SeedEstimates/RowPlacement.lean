import SectionConjecture.LogBound.SeedEstimates.WireVertical

/-!
# Integral basis changes on the main register

The determinant in trcal 238–246 is bounded in a Betti basis.
A change on the left of that integral matrix changes only the main
labels. Absorb it into the common permutation on the two sectors
before amplifying the action across the page.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds Transport PeriodCalibration
open Filter Matrix
open scoped Grid Alphabet

/-- An entry bound available in a suitable integral basis on the left.
The indices and determinant bound are fixed before any level is chosen. -/
def Reduces (I : Type) [Fintype I] [DecidableEq I] (D d : ℕ) : Prop :=
  ∀ A : Matrix I I ℤ, A.det ≠ 0 → A.det.natAbs ≤ D →
    ∃ g : GL I ℤ, (g.val * A).det = A.det ∧ ∀ i j, ((g.val * A) i j).natAbs ≤ d

/-- A common entry bound for every register of a finite format. -/
theorem common_bound {B : Type} [Finite B] (ι : B → Type)
    [∀ b, Fintype (ι b)] [∀ b, DecidableEq (ι b)] (D : ℕ)
    (rows : ∀ (I : Type) [Fintype I] [DecidableEq I] (D : ℕ), ∃ d, Reduces I D d) :
    ∃ d, ∀ b, Reduces (ι b) D d := by
  suffices h : ∀ᶠ d in atTop, ∀ b, Reduces (ι b) D d from h.exists
  refine eventually_all.mpr fun b => ?_
  obtain ⟨d, hd⟩ := rows (ι b) D
  filter_upwards [eventually_ge_atTop d] with n hn A hA hD
  obtain ⟨g, det, size⟩ := hd A hA hD
  exact ⟨g, det, fun i j => (size i j).trans hn⟩

variable {L : TensorBand}

/-- Changing the enumerations of the very same rank has no effect. -/
theorem Reduces.band {I : Type} [Fintype I] [DecidableEq I] {D d : ℕ}
    (h : Reduces I D d) (e : I = L.n) : Reduces L.n D d := by
  subst I
  rename_i f g
  cases Subsingleton.elim L.I.fin f
  cases Subsingleton.elim L.I.dec g
  exact h

private theorem through_columns (A : Matrix L.n L.n ℤ) (g : GL L.n ℤ)
    (rev : Bool) (t : Finset L.n) :
    let P := ∑ j ∈ t, pluck rev j (A.col j)
    left L (labels L g) * leaf L P = leaf L (g.val * P) * left L (labels L g) := by
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, mul_zero, leaf_zero, mul_one, one_mul]
  | @insert j t hj ih =>
    have h : left L (labels L g) * leaf L (pluck rev j (A.col j)) =
        leaf L (g.val * pluck rev j (A.col j)) * left L (labels L g) := by
      rw [mul_pluck]
      exact bypass L rev j (A.col j) g
    dsimp only at ih ⊢
    rw [Finset.sum_insert hj, mul_add, leaf_add, leaf_add, ← mul_assoc, h, mul_assoc, ih,
      mul_assoc]

/-- The integral change acts identically on the two sectors and leaves
the external wires alone. The actual ideal permutation is unchanged. -/
theorem placedIdeal_mul (A : Matrix L.n L.n ℤ) (τ : Equiv.Perm L.X) (g : GL L.n ℤ)
    (rev : Bool) :
    placedIdeal L (g.val * A) (labels L g * τ) rev = placedIdeal L A τ rev := by
  have h := through_columns (L := L) A g rev Finset.univ
  dsimp only at h
  rw [sum_pluck] at h
  have e : left L (labels L g) * pocket L A rev =
      pocket L (g.val * A) rev * left L (labels L g) := by
    cases rev
    · exact h
    · simp only [↓reduceIte, mul_neg] at h
      exact h
  unfold placedIdeal
  rw [map_mul, _root_.mul_inv_rev, mul_assoc, mul_assoc, ← mul_assoc (pocket _ _ _),
    ← e, ← mul_assoc (left L (labels L g))⁻¹, inv_mul_cancel_left, mul_assoc]

end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire
