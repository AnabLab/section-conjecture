import SectionConjecture.LogBound.EndpointFlags.Pair

/-!
# Deriving the common reference from the arc

Theorem 19.1 (`thm:pair5`), part (2). Give the tapped
presentation only on the arc. The common reading at its
own marked restriction is then determined.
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
variable {a : Cloud b K C i ι}
    (v : ∀ k, Paths (a.data k) h d)

variable [ValuedLatticeLaws]

/-- Pull the already chosen arc reference through the inverse
label change, keeping the two terminal modes. -/
def original (y : a.space W) : a.space W :=
  (TapChanges.move (R := a.labels) W a.sweep.modes
    (fun k => (v k).output.symm)).act y

variable (j : Test) (hj : j ≠ .H) (δ : Profile W) {t : ℝ} {y : a.space W}

include hj

/-- The pulled reading is a translate of the common presentation
at the original request. -/
theorem original_value
    (hy : y.val = shift (ValuedCenter.center ((target v j δ).tapped a.sweep.modes).lat) t) :
    (original v y).val =
      shift (ValuedCenter.center ((source v j δ).tapped a.sweep.modes).lat) t := by
  exact centered (along v j hj δ).symm hy

/-- Carry the derived common reading to the very same arc point. -/
theorem carries
    (hy : y.val = shift (ValuedCenter.center ((target v j δ).tapped a.sweep.modes).lat) t) :
    (shared v W).act (original v y) = y :=
  Component.ext ((centered (along v j hj δ) (original_value v j hj δ hy)).trans hy.symm)

end Cloud

end
end SectionConjecture.LogBound.EndpointFlags
