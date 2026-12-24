import SectionConjecture.LogBound.FrequencySlots.Still
import SectionConjecture.LogBound.EndpointFlags.Shared

/-!
# The frequency register on a shared marked path

Equations `eq:realproduct5` and `eq:ax5`. At the split
coordinate of the terminal correction the stationary mode
construction is available on both markings. Its width can be
the actual number of frequencies retained by a window.
-/

namespace SectionConjecture.LogBound.FrequencySlots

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

open EndpointFlags
open TorusActions FourierFrames OrderedBounds
open scoped Kronecker

variable (a : Shared b K C i) (D : ℕ+)

/-- Keep the full index of the chosen rack, so that points
can be entangled across the retained frequencies. -/
def marked : Shared b K C i where
  positions := a.positions
  final := a.final
  common := a.common
  start := a.start
  initial := a.initial
  steps := extend C i D a.steps a.final.left
  live := ⟨⟨⟨0, D.2⟩, Classical.choice a.live⟩⟩

/-- The step leaves the cost unchanged for any number of frequencies. -/
theorem total_eq : total (marked a D).steps = total a.steps := by
  refine cost_eq C i D a.steps a.final.left ?_
  change LocalWeights.UltrametricAbsoluteValue.ν (a.final.start i).val = 1
  rw [a.final.two, a.final.odd]

/-- The common gate on the full rack. -/
theorem common_eq : (marked a D).run.common = keep D a.run.common :=
  common _ C i D a.steps a.final.left

/-- The pre-correction arc gate on the full rack. -/
theorem arc_eq : (marked a D).run.arc = keep D a.run.arc :=
  arc _ C i D a.steps a.final.left

/-- The character ignores the frequency slot. In particular a
tapped flag is repeated with every retained frequency. -/
theorem read (j : Fin D) (x : a.run.labels) :
    (marked a D).indices.read (j, x) = a.indices.read x := by
  rfl

/-- The moving substitution makes no change to the frequency. -/
theorem move (M : AddAut (Columns Z.moving.α K)) (j : Fin D) (x : a.run.labels) :
    (marked a D).indices.move M (j, x) = (j, a.indices.move M x) := by
  rfl

end
end SectionConjecture.LogBound.FrequencySlots
