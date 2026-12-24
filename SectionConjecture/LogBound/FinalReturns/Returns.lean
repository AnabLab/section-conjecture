import SectionConjecture.LogBound.FinalReturns.TransAct
import SectionConjecture.LogBound.FinalReturns.Increment
import OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.Monodromy

/-!
# Descend every return of the first step

Section 18 and Lemma 21.5 (`lem:fixD`). The premise that
w₀ does not occur in the polynomial variables or the fixed
monomials ensures that the first mobile step acts through
simultaneous translations and additions from N.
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
    (hi : ∀ j, S.sel j ≠ i)
    (hd : S.D - 1 ≤ d₀)

include hp hw hi hd

/-- A set of permitted moves need only contain the generators
at the active letters and the translations on this one axis. -/
theorem returns_le (M : Set (JointFlags.Move (r.registers s ν)))
    (ht : ∀ z : Word K, shift b r s ν (Pi.single i z) ∈ M)
    (hs : ∀ a ∈ b.shape.active (tape b p w N) i,
      ∀ t e : Word K, shear b r s ν N a t e ∈ M) :
    b.shape.returns (tape b p w N) i (Word K) ≤ descending b r s ν M := by
  apply Polylogarithm.Shape.returns_le_of_residue
  · exact fun z => translation b r s ν M i hi z (ht z)
  · intro a ha t e
    exact single b r s ν M _ (hs a ha t e)
      (apply_residue b p w N r s ν hp hw ((b.shape.mem_active).mp ha).2 hd t e)

/-- In particular, all these returns have one simultaneous
representative at the target, with no dependence on a Taylor
order, a mode count or a label. -/
theorem returns :
    b.shape.returns (tape b p w N) i (Word K) ≤ descending b r s ν Set.univ :=
  returns_le b p w N r s ν hp hw hi hd Set.univ (fun _ => trivial)
    (fun _ _ _ _ => trivial)

end
end SectionConjecture.LogBound.FinalReturns
