import SectionConjecture.LogBound.FlagReceivers.Operand
import SectionConjecture.LogBound.SignalReadings.Places

/-!
# The raw pair on every receiving window

Sections 21.7 and 23.8. Use the common index for E, F, graph and V,
and pull back the arc index for H. Both endpoints are read after
the same isometry on a window.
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

open SignalReadings OperandTests Volume
attribute [local instance] Operands.lattice Operands.book Operands.metric Operands.priced

variable {n : ℕ} (e : Equiv.Perm (Fin n))
    (a : Fin n → Position b K C i h d W X)
    (δ : EndpointFlags.Profile W) (j : Test) (P : Operands.{1} n)

/-- Window location of the physical register for the given test. -/
def slot (k : Fin n) := if j = .H then e.symm k else k

/-- The register of each calculation may have its own names. -/
def pair (f : ∀ k, (a (slot e j k)).run.space W ≃ᵢ P.X k) : OperandTests.Points P where
  x k := f k (calculation (a (slot e j k)) j)
  y k := f k (realize (tap (a (slot e j k)) j δ))

/-- The unpermuted arc reference at H and the four original
references on the common side are read in these coordinates. -/
theorem located (f : ∀ k, (a (slot e j k)).run.space W ≃ᵢ P.X k)
    (y : Fin n → X) (h : ∀ k, (a k).At j (y (e k)) δ 0) :
    if j = .H then
      Places (pair e a δ j P f) (fun k => (a (e.symm k)).endpoint) y
    else
      Places (pair e a δ j P f) (fun k => (a k).point) (fun k => (a k).ref (y (e k))) := by
  have r (k : Fin n) := (recover _ j δ (h (slot e j k))).2
  by_cases hH : j = .H
  · rw [ite_eq_left hH]
    intro k
    refine ⟨fun z => f k ((a (slot e j k)).place.symm z),
      (f k).isometry.comp (a (slot e j k)).place.symm.isometry, ?_, ?_⟩
    · exact congrArg (f k) (by simpa only [ite_eq_left hH, slot] using (r k).1)
    · exact congrArg (f k) (by
        simpa only [slot, ite_eq_left hH, e.apply_symm_apply] using (r k).2)
  · rw [ite_eq_right hH]
    intro k
    refine ⟨fun z => f k ((a (slot e j k)).place.symm z),
      (f k).isometry.comp (a (slot e j k)).place.symm.isometry, ?_, ?_⟩
    · exact congrArg (f k) (by simpa only [ite_eq_right hH, slot] using (r k).1)
    · exact congrArg (f k) (by simpa only [ite_eq_right hH, slot] using (r k).2)

end
end SectionConjecture.LogBound.FlagReceivers
