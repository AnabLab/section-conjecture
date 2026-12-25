import SectionConjecture.LogBound.EndpointFlags.Shared
import SectionConjecture.LogBound.EndpointFlags.Stable

/-!
# The tapped family at the terminal gate

Lemma 21.5 (`lem:fixD`). Allow different ordered runs,
label counts, level schedules and truncation degrees at every
index with just the first correction code fixed.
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
open Tensor Schanuel Schanuel.Presentation Schanuel.ShiftedLattice Filter
open PadicSchanuel.LatticeGeometry
open OAI.Analysis
open scoped ValuedScan

variable {ι : Type} {W : ValuedEnvironment ι}

/-- An indexed family with common first code. -/
structure Cloud (b : RegisterMatch.Layout Z S I d₀) (K : Region)
    (C : b.shape.Code) (i : S.Q) (ι : Type) where
  data : ι → Shared b K C i
  first : ι → ℕ+
  second : ι → ℕ+

/-- The bounds needed by the tapped presentation. -/
structure Profile (W : ValuedEnvironment ι) where
  schedule : ι → Modes.Schedule
  bound : ι → ℝ
  mild : W.Mild (fun i => bound i / W.eps i)
  base : ∀ i, |(schedule i).base| ≤ bound i
  site : ∀ i j, |(schedule i).site j| ≤ bound i

namespace Cloud
variable (a : Cloud b K C i ι)

/-- The original register with all prior modes. -/
abbrev labels : Reg ι :=
  @Reg.mkOf ι (fun j => (a.data j).run.labels) _ _ (fun j => (a.data j).live)

/-- Perform the two corrections on the prescribed registers. -/
def sweep : Sweep C i K.len a.labels where
  first := a.first
  second := a.second
  root j := (a.data j).final
  action j := (a.data j).run.act

/-- Taps for a single reference on this family. -/
def flag (r : ι → Central Z.shape K h d) (s : ι → ℕ)
    (ν : ι → Request h d) (j : Test) (δ : Profile W) : Taps.Family W a.labels where
  flag k := (a.data k).indices.flag (r k) (s k) (ν k) j (δ.schedule k)
  bound := δ.bound
  mild := δ.mild
  base := δ.base
  site := δ.site

end Cloud

end
end SectionConjecture.LogBound.EndpointFlags
