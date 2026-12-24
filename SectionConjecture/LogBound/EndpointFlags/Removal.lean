import SectionConjecture.LogBound.EndpointFlags.Reference

/-!
# The final isometry in the shared position space

Equation (21.5) (`eq:strip5`), in the same space as
the assigned references on the whole list.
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

namespace Position
open Polylogarithm FinalReturns
variable (p : S.O → S.S → MonomialWeights S.Q)
    (w : S.O → I → MonomialWeights S.Q)
    (N : Z.inputs.α → MonomialWeights S.Q)
    (hp : ∀ o j, Independent i (p o j)) (hw : ∀ o j, Independent i (w o j))
    (hi : ∀ j, S.sel j ≠ i) (hd : S.D - 1 ≤ d₀)

include hp hw hi hd

/-- Drop the terminal pair at any one of the four references.
The input can be an arbitrary point. -/
theorem strip (a : Position b K (tape b p w N) i h d W X)
    (j : Test) (hj : j ≠ .H) (y : X) (ht : a.Tapped j y) (x : X) :
    dist (a.terminal x) y = dist x y := by
  obtain ⟨δ, t, hy⟩ := ht
  have ht' := Cloud.strip p w N hp hw hi hd a.run
    (fun k => (a.paths k).arc) (fun k => (a.paths k).s) (fun _ => origin h d)
    j hj δ hy (a.place.symm x)
  rw [← a.place.symm.dist_eq, terminal, a.place.symm_apply_apply, ht',
    a.place.symm.dist_eq]

end Position

end
end SectionConjecture.LogBound.EndpointFlags
