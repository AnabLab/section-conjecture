import SectionConjecture.LogBound.FinalReturns.Dual
import SectionConjecture.LogBound.FinalReturns.Returns

/-!
# Preservation for the actual scalar return group

Lemma 21.5 (`lem:fixD`). On the ambient labels the
restriction to the two original lists is used as the
partition map. The same element acts at every arity.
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

open JointFlags TorusCovariance
include hp hw hi hd

/-- On any repeated register, the very permutation used by the
Fourier formula acts through the predicted residual element. -/
theorem read_return (g : b.shape.returns (tape b p w N) i (Word K)) :
    ∃ w : (r.shared s ν).Γ Set.univ, ∀ (J : Type)
    (u : Labels (Columns Z.moving.α K) J) (z : Labels (b.shape.Wire → Word K) J),
      b.read u (TorusCovariance.dual J b.shape (2 ^ K.len) g.val z) =
        (r.shared s ν).ρ Set.univ J w (b.read u z) := by
  let G : descending b r s ν Set.univ :=
    ⟨g.val, returns b p w N r s ν hp hw hi hd g.property⟩
  exact ⟨descend b r s ν Set.univ G, fun _ _ _ => dual_effect b r s ν Set.univ G _ _⟩

/-- Each term preserves all four partitions, including their
extreme levels. This allows arbitrary products and inverses
of the sheet and translation matrices. -/
theorem preserves (g : b.shape.returns (tape b p w N) i (Word K))
    (J : Type) (j : Test) (hj : j ≠ .H) (l : ℕ) :
    let V := (r.registers s ν).reference j l
    ∃ e : Equiv.Perm (Labels V J), ∀
      (u : Labels (Columns Z.moving.α K) J) (z : Labels (b.shape.Wire → Word K) J),
      e (restrict V (b.read u z)) =
        restrict V (b.read u (TorusCovariance.dual J b.shape (2 ^ K.len) g.val z)) := by
  intro V
  obtain ⟨f, hf⟩ := read_return b p w N r s ν hp hw hi hd g
  obtain ⟨e, he⟩ := r.partitions s ν Set.univ J f j hj l
  refine ⟨e, fun u z => ?_⟩
  rw [hf]
  exact he _

end
end SectionConjecture.LogBound.FinalReturns
