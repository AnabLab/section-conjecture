import SectionConjecture.LogBound.FlagChanges.Common
import SectionConjecture.LogBound.FlagChanges.Partitions
import SectionConjecture.LogBound.MarkedWires.Projection

/-!
# The four restriction partitions after both transports

Section 21.7 (`sec:fivechecks`) and Lemma 21.5 (`lem:fixD`), Addendum Proposition `prop:partitions` with erratum A-2.
-/

namespace SectionConjecture.LogBound.FlagChanges

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid ValuedLattice DigitWindows Groups
open scoped Alphabet
open Filter Topology
open Flags DigitBlocks ScalarCopy Ranks Realization

variable {h d : ℕ}

open MarkedWires ShortTranslations

variable {K : Region} {Z : Systems} {a b : Ingress Z K h d}
variable {m s : ℕ} {ν : Request h d}

open JointFlags

namespace Transition

variable (t : Transition a b)

/-- The complete change on inputs. Apply the residual scalar
transport in the target frame after the shared transition. -/
def total (s : ℕ) (ν : Request h d) (I : Type)
    (M : Set (Move (b.central.registers s (origin h d))))
    (g : (b.central.shared s (origin h d)).Γ M) :
    Labels (a.central.registers s ν).AB I ≃
      Labels (b.central.registers s (origin h d)).AB I :=
  (labels (t.change s ν).both I).trans ((b.central.shared s (origin h d)).ρ M I g)

/-- A single complete change descends through all four
restrictions simultaneously. This holds for every element
of the generated group, including products and inverses. -/
theorem simultaneous (p : Aligned (t.change s ν))
    (I : Type) (M : Set (Move (b.central.registers s (origin h d))))
    (g : (b.central.shared s (origin h d)).Γ M) (j : Test) (hj : j ≠ .H) (l : ℕ) :
    ∃ e : Labels ((a.central.registers s ν).reference j l) I ≃
        Labels ((b.central.registers s (origin h d)).reference j l) I,
      ∀ x, e (restrict ((a.central.registers s ν).reference j l) x) =
        restrict ((b.central.registers s (origin h d)).reference j l)
          (t.total s ν I M g x) := by
  obtain ⟨e, he⟩ := p.partitions I j hj l
  obtain ⟨f, hf⟩ := b.central.partitions s (origin h d) M I g j hj l
  exact ⟨e.trans f, fun x => (congrArg f (he x)).trans (hf _)⟩

end Transition

end
end SectionConjecture.LogBound.FlagChanges
