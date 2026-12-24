import SectionConjecture.LogBound.EndpointFlags.Pull
import SectionConjecture.LogBound.Flags.Receiver

/-!
# One matched position in the receiver enumeration

Section 21.7 (`sec:fivechecks`). Use a single isometric
identification for all five readings at this position. The
registration of the windows can vary across positions.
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

variable [ValuedLatticeLaws] {X : Type} [PseudoMetricSpace X]

/-- One pair of calculations, including the point before the
terminal scalar operations. X is the ambient metric space used
by the list of all arc references. -/
structure Position (b : RegisterMatch.Layout Z S I d₀) (K : Region)
    (C : b.shape.Code) (i : S.Q) (h d : ℕ) (W : ValuedEnvironment ι)
    (X : Type) [PseudoMetricSpace X] where
  run : Cloud b K C i ι
  paths : ∀ k, Paths (run.data k) h d
  cost : OrderedBounds.Fits W run.cost
  place : run.space W ≃ᵢ X
  seed : run.space W

namespace Position
variable (a : Position b K C i h d W X)

/-- The point of the common calculation, before relabelling. -/
def point : X := a.place (Cloud.commonPoint a.cost a.seed)

/-- The only full endpoint, including the last two scalar
transports. In particular this specifies the point at H. -/
def endpoint : X := a.place (Cloud.arcPoint a.paths a.cost a.seed)

/-- Pull a reference from the arc to the common register. -/
def ref (y : X) : X := a.place (Cloud.original a.paths (a.place.symm y))

/-- Relabel all the marked coordinates together. -/
def shared (x : X) : X := a.place ((Cloud.shared a.paths W).act (a.place.symm x))

/-- The two terminal operations at this position. -/
def terminal (x : X) : X :=
  a.place ((a.run.sweep.gate W).act (a.place.symm x))

/-- The shared relabelling is an isometry on the whole component. -/
theorem iso : Isometry a.shared := by
  apply isometry_iff_dist_eq.mpr
  intro x y
  rw [shared, shared, a.place.dist_eq, ValuedAction.Gate.dist_eq, a.place.symm.dist_eq]

/-- Both orders of calculation give the same arc point. -/
theorem compose : a.terminal (a.shared a.point) = a.endpoint := by
  rw [terminal, shared, point, a.place.symm_apply_apply, a.place.symm_apply_apply,
    Cloud.compose, endpoint]

end Position

end
end SectionConjecture.LogBound.EndpointFlags
