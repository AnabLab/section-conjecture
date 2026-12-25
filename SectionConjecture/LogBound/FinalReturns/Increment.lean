import SectionConjecture.LogBound.FinalReturns.Motions
import SectionConjecture.LogBound.FinalReturns.Sheet

/-!
# Place the shear on both truncated outputs

Section 18, finite frame. The coefficient of every
monomial in the enlarged model sees the same operation
as in the smaller one, including all padded zeros.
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
variable (p : S.O → S.S → MonomialWeights S.Q)
    (w : S.O → I → MonomialWeights S.Q)
    (N : Z.inputs.α → MonomialWeights S.Q)


variable (r : Central Z.shape K h d) (s : ℕ) (ν : Request h d)
    {i : S.Q} (hp : ∀ o j, Independent i (p o j))
    (hw : ∀ o j, Independent i (w o j))
    {a : S.Q →₀ ℕ} (ha : a i ≠ 0) (hd : S.D - 1 ≤ d₀)

include hp hw ha hd

/-- The whole cross term is the increase on the two output
lists, with identical weights and sheet labels. -/
theorem increment (t e : Word K) (u : Register Z K) :
    pad S (b.outputs u) +
      b.shape.cross (e • b.shape.res (tape b p w N) a t) *ᵥ
        inputs S b.positive b.anchor (b.scalars u)
          (TorusActions.part S b.dup (duplicate u)) =
      pad S (b.outputs (applyBoth r s ν (shear b r s ν N a t e) u)) := by
  funext j
  rw [Pi.add_apply, scaled_sheet b p w N hp hw ha, pad, pad, sheared, map_add,
    addColumn_eq _ _ _ _ _ hd, coeffVec_apply, coeffVec_apply]
  exact (map_add (MvPolynomial.lcoeff (Word K) j.2.val) (fromCoeffs (b.outputs u j.1))
    (e • letter (fun k => (↑((N k).coeff a) : Word K)) a t S.D
      (side u (b.sides j.1)).2.2.1)).symm

/-- Apply the actual single-letter matrix, also when the number
of repeated polynomial inputs is zero. -/
theorem apply_residue (t e : Word K) (u : Register Z K) :
    (b.shape.residue (tape b p w N) a t e).val *ᵥ b.scalarWire u =
      b.scalarWire (applyBoth r s ν (shear b r s ν N a t e) u) := by
  rw [Polylogarithm.Shape.residue, Polylogarithm.Shape.val_shear,
    Polylogarithm.Shape.shearMat, fromBlocks_mulVec, one_mulVec, zero_mulVec,
    one_mulVec, zero_add, Layout.scalarWire, Layout.scalarWire, on_scalars, on_duplicate]
  change Sum.elim (pad S (b.outputs u) +
    b.shape.cross (e • b.shape.res (tape b p w N) a t) *ᵥ
      inputs S b.positive b.anchor (b.scalars u) (TorusActions.part S b.dup (duplicate u)))
    (inputs S b.positive b.anchor (b.scalars u) (TorusActions.part S b.dup (duplicate u))) = _
  rw [increment b p w N r s ν hp hw ha hd]
  rfl

end
end SectionConjecture.LogBound.FinalReturns
