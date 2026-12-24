import SectionConjecture.LogBound.EndpointFlags.Position

/-!
# References already given on the arc

Lemmas 21.4–21.5 (`lem:permfix`, `lem:fixD`). Use the tapped
presentation on the arc after subtracting each finite volume.
An additional fixed real translation is allowed.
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
variable (a : Position b K C i h d W X) (j : Test) (y : X)

/-- Value of the arc reading at the chosen marked point. -/
def At (δ : Profile W) (t : ℝ) : Prop :=
  (a.place.symm y).val =
    shift (ValuedCenter.center ((Cloud.target a.paths j δ).tapped a.run.sweep.modes).lat) t

/-- The form needed simultaneously at every position. -/
def Tapped : Prop := ∃ δ t, a.At j y δ t

/-- The reference calculated on the common side has the
corresponding tap on the original request with the same shift. -/
theorem source (hj : j ≠ .H) {δ : Profile W} {t : ℝ} (ht : a.At j y δ t) :
    (a.place.symm (a.ref y)).val =
      shift (ValuedCenter.center ((Cloud.source a.paths j δ).tapped a.run.sweep.modes).lat) t := by
  rw [ref, a.place.symm_apply_apply]
  exact Cloud.original_value a.paths j hj δ ht

/-- Relabel the derived common reading, retaining exactly the
chosen arc reference. -/
theorem carries (hj : j ≠ .H) (ht : a.Tapped j y) :
    a.shared (a.ref y) = y := by
  obtain ⟨δ, t, h⟩ := ht
  rw [shared, ref, a.place.symm_apply_apply, Cloud.carries a.paths j hj δ h,
    a.place.apply_symm_apply]

end Position

end
end SectionConjecture.LogBound.EndpointFlags
