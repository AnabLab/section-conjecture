import SectionConjecture.LogBound.RegisterMatch.Layout

/-!
# Translation on a coordinate absent from the input

Section 18 (`sec:code4`). Moving the single root of w₀
acts on the output polynomials by the original integral
translation, leaving the polynomial inputs unchanged.
-/

namespace SectionConjecture.LogBound.FinalReturns

noncomputable section
open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid ValuedLattice DigitWindows Groups
open scoped Alphabet
open Filter Topology
open Flags DigitBlocks ScalarCopy Ranks Realization

variable {h d : ℕ}

open MarkedWires ShortTranslations
open FlagChanges
open OAI.NumberTheory.Transcendence.PadicSchanuel
variable {K : Region} {Z : Systems} {S : Polylogarithm.Shape}

open PolyAction PolynomialFrames
variable {I : Type} [Fintype I] [DecidableEq I] {d₀ : ℕ}

open RegisterMatch Matrix PolynomialCopies
variable (b : RegisterMatch.Layout Z S I d₀)
open MvPolynomial Polylogarithm
variable (i : S.Q) (a : Word K)

/-- The packed polynomial input does not move, including
the added coordinates at the anchor. -/
theorem stationary (hi : ∀ j, S.sel j ≠ i)
    (x : S.S → Word K) (D : I → S.Pin → Word K) :
    b.shape.inMat (Pi.single i a) *ᵥ inputs S b.positive b.anchor x D =
      inputs S b.positive b.anchor x D := by
  rw [centres]
  have he : Pi.single i a ∘ S.sel = 0 := by
    funext j
    simp [hi j]
  have he' : recenter S D (Pi.single i a) = D := by
    funext j
    rw [recenter, he, center_zero, one_mulVec]
  rw [he']

include b in
omit [Fintype I] [DecidableEq I] in
/-- Translation commutes with inserting the extra degrees. -/
theorem pad_translate (v : S.Q → Word K) (z : S.O → Mon S.Q d₀ → Word K) :
    S.outMat v *ᵥ pad S z = pad S (fun o => centre d₀ v (z o)) := by
  apply S.out_ext
  intro o
  rw [S.outPoly_outMat, padded S z b.degree.le, padded S _ b.degree.le]
  exact (fromCoeffs_center v (z o)).symm

/-- The translation generator acts only in the original
two output slots. -/
theorem translate_columns (hi : ∀ j, S.sel j ≠ i)
    (x : S.S → Word K) (D : Z.duplicate.α → Word K) (z : S.O → Mon S.Q d₀ → Word K) :
    (b.shape.trans (Pi.single i a)).val *ᵥ
        PolynomialFrames.joined S b.positive b.anchor b.dup x D z =
      PolynomialFrames.joined S b.positive b.anchor b.dup x D
        (fun o => centre d₀ (Pi.single i a) (z o)) := by
  rw [Polylogarithm.Shape.val_trans, Polylogarithm.Shape.transMat, fromBlocks_mulVec,
    zero_mulVec, zero_mulVec, add_zero, zero_add]
  change Sum.elim (S.outMat (Pi.single i a) *ᵥ pad S z)
    (b.shape.inMat (Pi.single i a) *ᵥ inputs S b.positive b.anchor x
      (TorusActions.part S b.dup D)) = _
  rw [stationary b i a hi, pad_translate b]
  rfl

end
end SectionConjecture.LogBound.FinalReturns
