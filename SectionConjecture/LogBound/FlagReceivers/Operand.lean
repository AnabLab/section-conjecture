import SectionConjecture.LogBound.EndpointFlags.Reference
import SectionConjecture.LogBound.TapPrices.Realize

/-!
# The two raw operands of an actual test

Sections 21.7 and 23.8. Recover the original tapped lattice in
the common position for the four common tests. At H use the full
arc calculation and the arc presentation. In both cases membership
in the origin component follows from the given unshifted reference.
-/

namespace SectionConjecture.LogBound.FlagReceivers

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


open EndpointFlags TapPrices ValuedCenter

variable {ι : Type} {W : ValuedEnvironment ι} [ValuedLatticeLaws]
    {X : Type} [PseudoMetricSpace X]

/-- When the atlas is unshifted, the tapped lattice really lies in
the origin component, so the total extension recovers this point. -/
theorem realize_of_value {R : Reg ι} (r : ValuedPresentation W R.bulk R)
    {x : ValuedOriginComponent W R} (e : x.val = shift (center r.lat) 0) :
    Here r ∧ realize r = x := by
  rw [shift_zero] at e
  have hm : Here r := by
    unfold Here
    rw [← e]
    exact x.same
  exact ⟨hm, Component.ext (hm.realized.trans e.symm)⟩

variable (a : Position b K C i h d W X) (j : Test) (δ : EndpointFlags.Profile W)

/-- The actual calculated point in the physical register. -/
def calculation : a.run.space W :=
  if j = .H then Cloud.arcPoint a.paths a.cost a.seed
  else Cloud.commonPoint a.cost a.seed

/-- The tap is on the request used by the corresponding calculation. -/
def tap :=
  (if j = .H then Cloud.target a.paths j δ
   else Cloud.source a.paths j δ).tapped a.run.sweep.modes

/-- Both displayed operands with a single choice of coordinates.
At H the reference and the point are taken after the relabelling. -/
theorem recover {y : X} (hy : a.At j y δ 0) :
    Here (tap a j δ) ∧
    calculation a j = a.place.symm (if j = .H then a.endpoint else a.point) ∧
    realize (tap a j δ) = a.place.symm (if j = .H then y else a.ref y) := by
  by_cases h : j = .H
  · simp only [tap, calculation, ite_eq_left h]
    obtain ⟨hr, he⟩ := realize_of_value _ hy
    exact ⟨hr, (a.place.symm_apply_apply _).symm, he⟩
  · simp only [tap, calculation, ite_eq_right h]
    obtain ⟨hr, he⟩ := realize_of_value _ (a.source j y h hy)
    exact ⟨hr, (a.place.symm_apply_apply _).symm, he⟩

end
end SectionConjecture.LogBound.FlagReceivers
