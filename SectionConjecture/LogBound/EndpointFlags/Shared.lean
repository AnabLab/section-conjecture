import SectionConjecture.LogBound.EndpointFlags.Tap
import SectionConjecture.LogBound.EndpointFlags.Routing

/-!
# One ordered shared run and its terminal correction

Section 18 and Proposition `prop:scajunction`. The arc
marking at the last shared step is the actual initial
marking of the terminal correction.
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

open TerminalFrames LocalWeights
variable [HasFullValueGroup]
    {b : RegisterMatch.Layout Z S I d₀} {i : S.Q} {C : b.shape.Code}

/-- A single calculation with the same starting markings and
a prescribed junction. Each stage may use its own jet cutoff. -/
structure Shared (b : RegisterMatch.Layout Z S I d₀) (K : Region)
    (C : b.shape.Code) (i : S.Q) where
  positions : FI
  final : Correction C i K.len
  common : TorusActions.Endpoint (2 ^ K.len) final.start
  start : Vertex b.shape (2 ^ K.len)
  initial : start.first = start.second
  steps : Ordered LocalWeights.UltrametricAbsoluteValue.ν start
    (b.vertex common final.reference.left)
  live : Nonempty (steps.products (act b positions.α K)).labels

namespace Shared
variable (a : Shared b K C i)

/-- The label space and the two ordered matrices before the
correction. -/
abbrev run := a.steps.products (act b a.positions.α K)

/-- A common indexing by modes and the original label pair. -/
def indices : Modes (K := K) b a.positions.α a.run :=
  Modes.ordered b a.positions.α a.steps

/-- The moving change affects neither ordered scalar product,
even with all the intervening changes of root markings. -/
theorem passive (M : AddAut (Columns Z.moving.α K)) :
    a.run.Passive (a.indices.move M) :=
  a.indices.passive ((labels M a.positions.α).prodCongr (Equiv.refl _)) (fun _ => rfl)

/-- The product on the arc after the moving relabelling is the
shared permutation times the product on the common branch. -/
theorem comparison (M : AddAut (Columns Z.moving.α K)) :
    a.run.arc * matrix (a.indices.move M) =
      matrix (a.indices.bridge a.common a.final.reference.left M) * a.run.common := by
  have hv : Radicals.Tame (2 ^ K.len) LocalWeights.UltrametricAbsoluteValue.ν :=
    Or.inr ⟨LocalWeights.UltrametricAbsoluteValue.ultrametric,
      IntegralFrames.tame K.len a.final.odd⟩
  have he := a.steps.identity (act b a.positions.α K) hv a.initial
  change a.run.arc = label a.run.act a.common a.final.reference.left * a.run.common at he
  rw [← (a.passive M).2.2.eq, he, label, ← mul_assoc, ← map_mul]
  rfl

end Shared

end
end SectionConjecture.LogBound.EndpointFlags
