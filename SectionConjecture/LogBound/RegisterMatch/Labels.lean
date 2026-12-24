import SectionConjecture.LogBound.RegisterMatch.Addition
import SectionConjecture.LogBound.RegisterMatch.Dual
import SectionConjecture.LogBound.RegisterMatch.Change
import SectionConjecture.LogBound.FlagChanges.Partitions

/-!
# Simultaneous pullback of the two label sets

Section 20 and Lemma 21.5. Use the original moving and
scalar registers. The label map is surjective with no choice
of a linear lift, and uses the same positions in both frames.
-/

namespace SectionConjecture.LogBound.RegisterMatch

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

namespace Layout

variable (b : Layout Z S I d₀)

variable {J : Type}

/-- Pull a pair of label strings back to the original, unreduced
registers. The same position is used in each string. -/
def read (u : JointFlags.Labels (Columns Z.moving.α K) J)
    (z : JointFlags.Labels (b.shape.Wire → Word K) J) : JointFlags.Labels (Register Z K) J :=
  fun i => pull (b.place K) (productChar (u i) (z i))

/-- At each position the character value is the product of the
two values on the actual input. -/
theorem applied (u : JointFlags.Labels (Columns Z.moving.α K) J)
    (z : JointFlags.Labels (b.shape.Wire → Word K) J) (i : J) (x : Register Z K) :
    b.read u z i x = u i (moving x) * z i (b.scalarWire x) := rfl

/-- Every label on the original registers is obtained. No
injectivity of the restriction on ambient labels is claimed. -/
theorem onto (x : JointFlags.Labels (Register Z K) J) :
    ∃ u z, b.read u z = x := by
  have hp (i : J) : ∃ (a : AddChar (Columns Z.moving.α K) ℂ)
      (w : AddChar (b.shape.Wire → Word K) ℂ), pull (b.place K) (productChar a w) = x i := by
    obtain ⟨c, hc⟩ := full (b.place K) (b.injective K) (x i)
    obtain ⟨a, w, rfl⟩ := separate c
    exact ⟨a, w, hc⟩
  choose a w h using hp
  exact ⟨a, w, funext h⟩

end Layout

end
end SectionConjecture.LogBound.RegisterMatch
