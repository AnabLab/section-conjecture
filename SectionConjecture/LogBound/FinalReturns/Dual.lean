import SectionConjecture.LogBound.FinalReturns.Descent
import SectionConjecture.LogBound.TorusCovariance.Dual

/-!
# The residual effect on labels

Lemma 21.5 (`lem:fixD`). Apply the dual action to
the larger frame and pull the result back to the original
inputs. The moving character is arbitrary.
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

open TorusCovariance
variable {J : Type}

/-- Descending the matrix and acting contragrediently commutes
with restriction from the ambient label space. -/
theorem dual_effect (G : descending b r s ν M)
    (u : Labels (Columns Z.moving.α K) J)
    (z : Labels (b.shape.Wire → Word K) J) :
    b.read u (TorusCovariance.dual J b.shape (2 ^ K.len) G.val z) =
      (r.shared s ν).ρ M J (descend b r s ν M G) (b.read u z) := by
  let g := descend b r s ν M G
  funext j
  refine AddChar.ext _ _ fun x => ?_
  obtain ⟨y, rfl⟩ := g.toAdd.val.surjective x
  change b.read u (TorusCovariance.dual J b.shape (2 ^ K.len) G.val z) j (g.toAdd.val y) =
    b.read u z j (g.toAdd.val.symm (g.toAdd.val y))
  rw [AddEquiv.symm_apply_apply]
  erw [Layout.applied, Layout.applied]
  have hy := descended b r s ν M G y
  change Layout.moving (g.toAdd.val y) = _ ∧ b.scalarWire (g.toAdd.val y) = _ at hy
  erw [hy.1, hy.2]
  exact congrArg (u j (Layout.moving y) * ·) (TorusCovariance.pairing J G.val z j _)

end
end SectionConjecture.LogBound.FinalReturns
