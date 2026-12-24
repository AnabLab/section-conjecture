import SectionConjecture.LogBound.FinalReturns.Weights

/-!
# One sheet gives the same shear on both lists

Section 18 (`sec:code4`). Use the packed shape's
residue matrix itself. All original monomials are constant
in the special variable and can be ignored on this sheet.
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

variable {i : S.Q}
  (hp : ∀ o j, Independent i (p o j))
  (hw : ∀ o j, Independent i (w o j))
  {a : S.Q →₀ ℕ} (ha : a i ≠ 0)

include hp hw ha

/-- The cross matrix for one letter adds the polynomial from
the N slots of precisely the chosen side. -/
theorem sheet (t : Word K) (u : Register Z K) (j : S.Out) :
    (b.shape.cross (b.shape.res (tape b p w N) a t) *ᵥ
      inputs S b.positive b.anchor (b.scalars u)
        (TorusActions.part S b.dup (duplicate u))) j =
      coeff j.2.val (letter (fun k => (↑((N k).coeff a) : Word K)) a t S.D
        (side u (b.sides j.1)).2.2.1) := by
  rw [tape, sheet_effect]
  have hadd (f g : MonomialWeights S.Q) : coeff a (f + g) = coeff a f + coeff a g :=
    map_add (MvPolynomial.lcoeff ℤ a) f g
  simp only [Pi.add_apply, hadd, fun o j => hp o j a ha, zero_add,
    fun o j => hw o j a ha, Int.cast_zero, map_zero, zero_mul, Finset.sum_const_zero,
    add_zero, active b N]

/-- The exponent used by the return is unrestricted. -/
theorem scaled_sheet (t e : Word K) (u : Register Z K) (j : S.Out) :
    (b.shape.cross (e • b.shape.res (tape b p w N) a t) *ᵥ
      inputs S b.positive b.anchor (b.scalars u)
        (TorusActions.part S b.dup (duplicate u))) j =
      coeff j.2.val (e • letter (fun k => (↑((N k).coeff a) : Word K)) a t S.D
        (side u (b.sides j.1)).2.2.1) := by
  rw [map_smul, smul_mulVec, Pi.smul_apply, sheet b p w N hp hw ha]
  exact (map_smul (MvPolynomial.lcoeff (Word K) j.2.val) e _).symm

end
end SectionConjecture.LogBound.FinalReturns
