import SectionConjecture.LogBound.PhysicalWindows.Finish
import SectionConjecture.LogBound.FlagReceivers.Operand
import SectionConjecture.LogBound.WindowErrors.Local

/-!
# The five first operands from one unsplit array

Section 22 after Lemma 22.1. Make one position per window
of a marking from the actual scanned array, using no product
assumption on its frequency coordinates. The passive gate can be
chosen before the window.
-/

namespace SectionConjecture.LogBound.PhysicalWindows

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

open Tensor Schanuel Schanuel.Presentation Schanuel.ShiftedLattice
open PadicSchanuel.LatticeGeometry
open OAI.Analysis
open scoped ValuedScan
open Schanuel.Window (belt rack)
open FrequencySlots

variable {ι : Type} (a : Cloud b K C i ι) (m : ι → ℕ)
    [∀ j, NeZero (m j)]

open Schanuel.Circuit SmallSpaces
variable [OperatorBounds] {β : ChargeScale ι} (s : ι → Side)
    (p : ∀ j, NonarchimedeanPrice ℂ (β.t j))

local notation "W" => β.envₚ s p

open ValuedAction FlagReceivers
open ValuedScan (scan)

variable {a s p} {P : ℕ} [NeZero P]
    {X : Type} [PseudoMetricSpace X]
    (v : ∀ j, Paths (a.data j) h d) (hc : OrderedBounds.Fits (β.envₚ s p) a.cost)
    (x : ValuedOriginComponent (β.envₚ s p) ((belt P m).prod (active a)))
    (f : Fin P → (family a m).space (β.envₚ s p) ≃ᵢ X)

/-- A measured position separately for each window. Only
the realization in the common small space can vary with the
window in addition to the scan itself. -/
def sample (k : Fin P) : Position b K C i h d W X where
  run := family a m
  paths := paths m v
  cost := fits m hc
  place := f k
  seed := (place a m s p).symm (scan k x)

/-- Keep the full terminal operation precisely at H. -/
def leftGate (j : Test) : Gate W (active a) :=
  if j = .H then last v hc else Cloud.commonGate hc

/-- For each test the marked first operand in the receiving
register equals a scan after one fixed full gate. -/
theorem first (k : Fin P) (j : Test) :
    place a m s p (calculation (sample m v hc x f k) j) =
      scan k (((leftGate v hc j).passive (belt P m)).act x) := by
  rw [Gate.commute, leftGate, calculation]
  by_cases hj : j = .H
  · rw [ite_eq_left hj, ite_eq_left hj]
    change place a m s p (Cloud.arcPoint (paths m v) (fits m hc)
      ((place a m s p).symm (scan k x))) = _
    rw [finish, IsometryEquiv.apply_symm_apply]
  · rw [ite_eq_right hj, ite_eq_right hj]
    change place a m s p (Cloud.commonPoint (fits m hc)
      ((place a m s p).symm (scan k x))) = _
    rw [common, IsometryEquiv.apply_symm_apply]

end
end SectionConjecture.LogBound.PhysicalWindows
