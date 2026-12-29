import SectionConjecture.LogBound.MarkedWindows.LeafRows
import SectionConjecture.LogBound.MarkedWindows.ReceiverAllowance
import SectionConjecture.LogBound.ReceiverSize.ScaledCost

/-!
# The finite receiver bound at the issued rows

Trchoice 96–116 and 371–425, trwindow 314–358. Each lift and marking
may have its own fixed coordinate bound. Only the normalized ramp,
reset, last and transfer allowances enter the common coefficient. The
argument keeps the actual three gates of the row at both tests.
-/

set_option autoImplicit false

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
variable {K : Region} {Z : Systems} {S : Polylogarithm.Shape}

open PolyAction PolynomialFrames
variable {I : Type} [Fintype I] [DecidableEq I] {d₀ : ℕ}

open Matrix RegisterMatch JointFlags NominatedFrames TorusCovariance
open scoped Classical
attribute [local instance] TorusCovariance.Run.fin TorusCovariance.Run.dec Lifts.finite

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
open FlagTests PlacementMean ValuedProducts
open TapTemplates (row)

attribute [local instance] Row.ne EndpointFlags.Paths.group

variable [OperatorBounds]


variable {Lf : Lifts h d} {i₀ : ℕ} {P : ℕ} [NeZero P] {β : ChargeScale ℕ} {s : ℕ → Side}
    {p : ∀ j, NonarchimedeanPrice ℂ (β.t j)} {Xc : Type} [PseudoMetricSpace Xc]
    {Rg : Ingress Z K h d} {nr lp : ℕ} {τp : ℕ → ℕ} {L : Type}


open LocalWeights.UltrametricAbsoluteValue

variable (F : LeafRows Lf i₀ b K C i P β s p Xc Rg nr lp τp L)

local notation "W₀" => β.envₚ s p

/-- Apply `PricedMenu.seed_receiver` to this conclusion with
`K₁ = w.bounds.receiver j`. The resulting bound at the issued price
is the gate premise of `LeafRows.frozen_cover`, or of
`LeafRows.shared_cover` with the issued reset. -/
theorem LeafRows.receiver_gates
    (last transfer : ∀ z, Gate W₀ (active (F.rows z).run))
    (T : Fin F.M → ℕ → ScalarRun.Toward b K C i)
    (first second : Fin F.M → ℕ → ℕ+)
    (same : ∀ z, (F.rows z).run =
      ScalarRun.cloud (fun k => (T z k).run) τp lp (first z) (second z))
    {ρ A R U V K₁ : ℝ} (hρ : 0 < ρ)
    (values : ∀ z, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ k in β.U,
      (∀ a, |Real.log (ν ((T z k).final.start a).val)| ≤ B) ∧
      |Real.log (ν (T z k).u₀.val)| ≤ B)
    (ramp : ∀ z, ∀ᶠ k in β.U, β.t k * ((T z k).D : ℝ) *
      OrderedBounds.size (T z k).u₀ ((T z k).final.start (T z k).a₀) ≤ ρ * A)
    (hr : ∀ z, WireDecay.Within (F.resets z) (ρ * R))
    (hl : ∀ z, WireDecay.Within (last z) (ρ * U))
    (ht : ∀ z, WireDecay.Within (transfer z) (ρ * V))
    (hK : 5 / 3 * (1 + 3 * A) + R + (V + U) ≤ K₁) (j : Test) :
    ∀ z, ∃ a b d : ℝ,
      WireDecay.Within (WindowReindex.product ((F.calculation z).leftGate j) (F.resets z)) a ∧
      WireDecay.Within (last z) b ∧ WireDecay.Within (transfer z) d ∧
      a + (d + b) ≤ ρ * K₁ := by
  intro z
  obtain ⟨B, hB, hy⟩ := values z
  have hc := ReceiverSize.scaled_cost (W := W₀) (T z) τp lp (first z) (second z)
    hB hρ hy (A := A) (ramp z)
  rw [← same z] at hc
  exact (F.rows z).forward_allowance (F.aligned_rows z) j (F.resets z) (last z)
    (transfer z) hρ.le hc (hr z) (hl z) (ht z) hK

end
end SectionConjecture.LogBound.MarkedWindows
