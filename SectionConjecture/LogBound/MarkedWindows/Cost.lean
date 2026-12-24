import SectionConjecture.LogBound.MarkedWindows.Order

/-!
# Charge the two physical operands to the full instructions

Lemma 22.1 and the first replacement in §23.8. This comparison
is on the pair that carries the measured flags. Only the order
of the H test uses the inverse permutation.
-/

namespace SectionConjecture.LogBound.MarkedWindows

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

open Schanuel.Circuit ValuedAction
open ValuedScan (scan)
open PhysicalWindows
open Schanuel.Pairing

variable [OperatorBounds] {ι : Type} {β : ChargeScale ι} {s : ι → Side}
    {p : ∀ j, NonarchimedeanPrice ℂ (β.t j)}
    {X : Type} [PseudoMetricSpace X] {P : ℕ} [NeZero P]

local notation "W" => β.envₚ s p

open FlagReceivers Volume WindowErrors
attribute [local instance] Row.ne Operands.lattice Operands.book Operands.metric Operands.priced

variable {n r : ℕ} {α : Type} {u v : Term α} {R σ : ℝ}
    (a : Fin r → Row b K C i h d P (β.envₚ s p) X)
    (o : Fin n ≃ Fin r × Fin P) (e : Equiv.Perm (Fin n)) (j : Test)
    (A : ∀ t, (a t).Program u v)
    (hn : 0 < n) (hR : 0 < R)


variable (δ : EndpointFlags.Profile (β.envₚ s p)) (y : ∀ t, (a t).full)
    (hδ : ∀ z, (δ.schedule z).base = 0)
    (hy : ∀ t, (y t).val = ValuedCenter.center
      (repeated (a t).m (a t).paths j δ P).rep.lat)
    (ht : ∀ k, TapPrices.Here (tap (population a o k) j δ))

include hδ hy ht

/-- Equality of the measured pair and the scanned full-array pair
in each of the n output registers. -/
theorem same :
    pair a o e j A hn hR δ =
      Local.points (fun t => (A t).receiver j) (order o e j) hn hR
        (fun t => (A t).left) (fun t => (A t).right (y t)) := by
  refine congrArg₂ OperandTests.Points.mk ?_ ?_
  · exact funext fun k => (A (order o e j k).1).first j (order o e j k).2
  · exact funext fun k => (A (order o e j k).1).second j δ hδ _ (hy _)
      (order o e j k).2 (ht (FlagReceivers.slot e j k))

/-- The only error charged here is that of the two full instructions
on each marking, before the two last gates and the transfer. -/
theorem first
    (h₁ : ∑ t, dist (A t).left (((A t).receiver j).output u) ^ 2 ≤ r * (σ * R) ^ 2)
    (h₂ : ∑ t, dist ((A t).right (y t)) (((A t).receiver j).output v) ^ 2 ≤
      r * (σ * R) ^ 2) :
    (pair a o e j A hn hR δ).Close (OperandTests.compiled _) σ := by
  rw [same a o e j A hn hR δ y hδ hy ht]
  exact Local.first _ _ hn hR _ _ h₁ h₂

end
end SectionConjecture.LogBound.MarkedWindows
