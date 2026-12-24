import SectionConjecture.LogBound.EndpointFlags.Cloud

/-!
# Removing the correction on each tapped reference

Lemma 21.5 (`lem:fixD`), finite place. The omitted
flag H requires a signed estimate. No preservation at H is
used here.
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

namespace Cloud
open Polylogarithm FinalReturns
variable (p : S.O → S.S → MonomialWeights S.Q)
    (w : S.O → I → MonomialWeights S.Q)
    (N : Z.inputs.α → MonomialWeights S.Q)
    (hp : ∀ o j, Independent i (p o j)) (hw : ∀ o j, Independent i (w o j))
    (hi : ∀ j, S.sel j ≠ i) (hd : S.D - 1 ≤ d₀)
    (a : Cloud b K (tape b p w N) i ι)
    (r : ι → Central Z.shape K h d) (s : ι → ℕ)
    (ν : ι → Request h d) (j : Test) (hj : j ≠ .H) (δ : Profile W)

include hp hw hi hd hj

/-- All the required partition permutations for the actual
first-step return group. -/
theorem compatible : a.sweep.Compatible (a.flag r s ν j δ) :=
  Eventually.of_forall fun k =>
    (a.data k).indices.stable p w N hp hw hi hd (r k) (s k) (ν k) (δ.schedule k) j hj

variable [ValuedLatticeLaws] {y : ValuedOriginComponent W (a.labels.prod a.sweep.modes)}
    {t : ℝ}

/-- After the volume correction and any further real shift,
the distance is unchanged, for all input points. -/
theorem strip
    (hy : y.val = shift (ValuedCenter.center ((a.flag r s ν j δ).tapped a.sweep.modes).lat) t)
    (x : ValuedOriginComponent W (a.labels.prod a.sweep.modes)) :
    dist ((a.sweep.gate W).act x) y = dist x y := by
  exact a.sweep.strip _ (compatible p w N hp hw hi hd a r s ν j hj δ) hy x

end Cloud

end
end SectionConjecture.LogBound.EndpointFlags
