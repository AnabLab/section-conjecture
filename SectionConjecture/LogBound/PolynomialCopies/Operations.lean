import SectionConjecture.LogBound.PolynomialCopies.Coefficients
import SectionConjecture.LogBound.PolynomialCopies.Shape

/-!
# Read all the multiplier operations at once

The polynomial extension of §16 (`sec:merge`) uses the
identity differential operator on each original block.
A single first Hasse derivative on the larger model realizes
that identity on the chosen block and zero on all the others.
-/

namespace SectionConjecture.LogBound.PolynomialCopies

noncomputable section

open OAI.NumberTheory.Transcendence PolyAction MvPolynomial
open OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm

variable {A I : Type} [CommRing A] [Fintype I] [DecidableEq I]
  (s : Shape) (h : 1 < s.D) (y : s.Y)

/-- Project from a derivative on the larger formal polynomial to a
single polynomial on the original logarithms. -/
theorem route (P : I → MvPolynomial s.Y A) (i : I) :
    rename (model s h y I).sel
      (hasse (axis s.d i).val (join y P)) = rename s.sel (P i) := by
  change rename (s.sel ∘ fold y I) (hasse (Finsupp.single (.inr i) 1) (join y P)) = _
  rw [← rename_rename]
  exact congrArg (rename s.sel) (read y P i)

/-- Only the selected derivative entries can contribute to the
polynomial input. There is no restriction on the scalar entries. -/
def Supported (F : (model s h y I).Lifts A) : Prop :=
  ∀ o j, (¬∃ i : I, axis s.d i = j) → F o (.inr j) = 0

/-- The pinned operator on one joined polynomial is the sum of
the prescribed ordinary multiplier operations. -/
theorem evaluate {F : (model s h y I).Lifts A} (hF : Supported s h y F)
    (o : s.O) (P : I → MvPolynomial s.Y A) :
    (model s h y I).polyOp F o (join y P) =
      ∑ i, F o (.inr (axis s.d i)) * rename s.sel (P i) := by
  classical
  let a : I → (model s h y I).Pin := axis s.d
  rw [Shape.polyOp_apply, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image a)) ?_]
  · rw [Finset.sum_image (distinct s.d).injOn]
    exact Finset.sum_congr rfl fun i _ => congrArg (_ * ·) (route s h y P i)
  · intro j _ hj
    have hn : ¬∃ i : I, axis s.d i = j := by simpa [a] using hj
    rw [hF _ _ hn, zero_mul]

end
end SectionConjecture.LogBound.PolynomialCopies
