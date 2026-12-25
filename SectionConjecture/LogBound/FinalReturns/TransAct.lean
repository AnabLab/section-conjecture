import SectionConjecture.LogBound.FinalReturns.Motions
import SectionConjecture.LogBound.FinalReturns.Translation
import SectionConjecture.LogBound.FinalReturns.Subgroup

/-!
# Apply the actual translation generator

Section 18. The resulting matrix belongs to the subgroup
with a simultaneous action on the original lists.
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

open RegisterMatch JointFlags Matrix PolynomialCopies
variable (b : Layout Z S I d₀)
variable (r : Central Z.shape K h d) (s : ℕ) (ν : Request h d)
variable (M : Set (JointFlags.Move (r.registers s ν)))
    {G H : GL b.shape.Wire (Word K)}

variable (i : S.Q) (hi : ∀ j, S.sel j ≠ i)
include hi

/-- The ambient translation belongs to the descending subgroup. -/
theorem translation (a : Word K)
    (hm : shift b r s ν (Pi.single i a) ∈ M) :
    b.shape.trans (Pi.single i a) ∈ descending b r s ν M := by
  apply single b r s ν M _ hm
  intro u
  rw [Layout.scalarWire, Layout.scalarWire, translate_columns b i a hi,
    on_scalars, on_duplicate]
  exact congrArg (PolynomialFrames.joined S b.positive b.anchor b.dup (b.scalars u)
    (duplicate u)) (funext fun o => (shifted b r s ν _ u o).symm)

end
end SectionConjecture.LogBound.FinalReturns
