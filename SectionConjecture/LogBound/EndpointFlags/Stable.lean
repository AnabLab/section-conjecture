import SectionConjecture.LogBound.EndpointFlags.Flag

/-!
# The four terminal stabilizers

Lemma 21.5 (`lem:fixD`). Use the actual first-step
permutation on the full space of earlier modes.
-/

namespace SectionConjecture.LogBound.EndpointFlags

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
variable {K : Region} {Z : Systems} {S : Polylogarithm.Shape} {A : Type} [AddCommGroup A]
    {Y : A} {y : S.Q → ℂˣ}

open PolyAction PolynomialFrames
variable {I : Type} [Fintype I] [DecidableEq I] {d₀ : ℕ}

open Matrix RegisterMatch JointFlags NominatedFrames TorusCovariance
open scoped Classical
attribute [local instance] TorusCovariance.Run.fin TorusCovariance.Run.dec

namespace Modes
variable {b : RegisterMatch.Layout Z S I d₀} {J : Type}
    {t : Run b.shape (2 ^ K.len)} (e : Modes (K := K) b J t)
open Polylogarithm FinalReturns
variable (p : S.O → S.S → MonomialWeights S.Q)
    (w : S.O → I → MonomialWeights S.Q)
    (N : Z.inputs.α → MonomialWeights S.Q)
    {i : S.Q} (hp : ∀ o j, Independent i (p o j))
    (hw : ∀ o j, Independent i (w o j))
    (hi : ∀ j, S.sel j ≠ i) (hd : S.D - 1 ≤ d₀)
    (r : Central Z.shape K h d) (s : ℕ) (ν : Request h d)

include hp hw hi hd

/-- All the pinned returns for the first code give simultaneous
permutations of the indicated quotient labels. -/
theorem stable [Fintype J] (δ : Schedule) (j : Test) (hj : j ≠ .H)
    (g : b.shape.returns (tape b p w N) i (Word K)) :
    (e.flag r s ν j δ).Preserves (t.act g.val) :=
  fun l => e.permutes p w N hp hw hi hd r s ν g j hj (δ.level l)

end Modes

end
end SectionConjecture.LogBound.EndpointFlags
