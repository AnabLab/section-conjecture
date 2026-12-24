import SectionConjecture.LogBound.EndpointFlags.Read
import SectionConjecture.LogBound.TerminalFrames.Strip

/-!
# Taps in original coordinates

Lemma 21.5 (`lem:fixD`). The terminal permutations act
on a label set already containing all earlier mode slots.
A tap reads on the unreduced registers of the two lists.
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

/-- The change of labels descends even with all the previous
modes present, simultaneously for the four tested references. -/
theorem permutes (g : b.shape.returns (tape b p w N) i (Word K))
    (j : Test) (hj : j ≠ .H) (l : ℕ) :
    let V := (r.registers s ν).reference j l
    ∃ p' : Equiv.Perm (Labels V J), ∀ x,
      p' (restrict V (e.read x)) = restrict V (e.read (t.act g.val x)) := by
  intro V
  obtain ⟨f, hf⟩ := preserves b p w N r s ν hp hw hi hd g J j hj l
  refine ⟨f, fun x => ?_⟩
  rw [read, read, e.action]
  exact hf _ _

end Modes

end
end SectionConjecture.LogBound.EndpointFlags
