import SectionConjecture.LogBound.ArcCharts.Return
import SectionConjecture.LogBound.TapDistances.Arc

/-!
# All arc charts on a common split diagram

Sections 16 and 21.5. A chart on the arc can be chosen
before any test. Its change of torus coordinates is applied even
when the two bases of cycles already agree.
-/

namespace SectionConjecture.LogBound.ArcCharts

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

variable {ι : Type}

open EndpointFlags

open Schanuel.Circuit FlagTests TapCoordinates
variable [OperatorBounds] {β : ChargeScale ι} {F : DenseValueField}
    (s : ι → Side) (p : ∀ i, NonarchimedeanPrice ℂ (β.t i))
    {X : Type} [MetricSpace X]
    (a : Position b K C i h d (β.envₚ s p) X)
    (R : Ingress Z K h d) (n : ℕ)

open TapDistances
attribute [local instance] EndpointFlags.Paths.group

/-- The fixed split diagram, with the constant hyperplane. -/
abbrev diagram := R.central.coefficients.presentation n (origin h d)

/-- Declare the original coordinates on the split arc. -/
def Split : Prop :=
  ∀ᶠ k in β.U, (a.paths k).R = R ∧ (a.paths k).s = n ∧
    (a.paths k).c.path.root = (a.paths k).r.path.root

/-- Return all the characters to the fixed coordinates. The root
and the labels of the cycles are not part of the resulting group type. -/
def coordinates (k : ι) :
    AddChar (Register Z K) ℂ ≃ AddChar (diagram R n).registers.AB ℂ :=
  chart b.dup (a.paths k).R (a.paths k).r (a.paths k).c (a.paths k).s

omit [OperatorBounds] in
/-- A single chart with a common split root gives the actual
partition of each subgroup at every tap. -/
theorem five (hs : Split s p a R n) (j : Test) :
    TapDistances.Agrees s p a (diagram R n).registers (coordinates s p a R n) j := by
  filter_upwards [hs] with k hk l
  rcases hk with ⟨rfl, rfl, he⟩
  exact agreement b.dup (a.paths k).R (a.paths k).r (a.paths k).c he (a.paths k).s j l

end
end SectionConjecture.LogBound.ArcCharts
