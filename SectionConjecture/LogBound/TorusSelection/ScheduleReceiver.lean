import SectionConjecture.LogBound.MarkedWindows.ReceiverGates

/-!
# Uniform receiver allowance for a finite list of rates

Trchoice 348–425. The finite list contains rates chosen before the
programs. The scalar runs and all three gates can vary at every issue
subject to their individual price comparisons.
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

/-- Costs for one type of receiver, fixed before any test or lift. -/
structure ReceiverFees where
  ramp : ℝ
  reset : ℝ
  last : ℝ
  transfer : ℝ

section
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

/-- The reset and the two outgoing gates are the very ones used on the
row. All four rates are read from one template chosen at the issue. -/
structure LeafRows.RealizesFees
    (last transfer : ∀ z, Gate W₀ (active (F.rows z).run))
    (T : Fin F.M → ℕ → ScalarRun.Toward b K C i)
    (first second : Fin F.M → ℕ → ℕ+) (ρ : ℝ) (f : ReceiverFees) : Prop where
  same : ∀ z, (F.rows z).run =
    ScalarRun.cloud (fun k => (T z k).run) τp lp (first z) (second z)
  pos : 0 < ρ
  values : ∀ z, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ k in β.U,
    (∀ a, |Real.log (ν ((T z k).final.start a).val)| ≤ B) ∧
    |Real.log (ν (T z k).u₀.val)| ≤ B
  ramp : ∀ z, ∀ᶠ k in β.U, β.t k * ((T z k).D : ℝ) *
    OrderedBounds.size (T z k).u₀ ((T z k).final.start (T z k).a₀) ≤ ρ * f.ramp
  reset : ∀ z, WireDecay.Within (F.resets z) (ρ * f.reset)
  lastGate : ∀ z, WireDecay.Within (last z) (ρ * f.last)
  transferGate : ∀ z, WireDecay.Within (transfer z) (ρ * f.transfer)

/-- Apply the scheduled rate at every realization of this template,
on the actual reset at the test and the actual two outgoing gates. -/
def LeafRows.AtFees (f : ReceiverFees) (K₁ : ℝ) : Prop :=
  ∀ (last transfer : ∀ z, Gate W₀ (active (F.rows z).run))
    (T : Fin F.M → ℕ → ScalarRun.Toward b K C i)
    (first second : Fin F.M → ℕ → ℕ+) (ρ : ℝ),
    F.RealizesFees last transfer T first second ρ f →
    ∀ (j : Test) z, ∃ a b d : ℝ,
      WireDecay.Within (WindowReindex.product ((F.calculation z).leftGate j) (F.resets z)) a ∧
      WireDecay.Within (last z) b ∧ WireDecay.Within (transfer z) d ∧
      a + (d + b) ≤ ρ * K₁

/-- One bound for all five tests, at any size of panel. -/
def ReceiverFees.Covers (f : ReceiverFees) (K₁ : ℝ) : Prop :=
  5 / 3 * (1 + 3 * f.ramp) + f.reset + (f.transfer + f.last) ≤ K₁ ∧
  ∀ {h d : ℕ} {K : Region} {Z : Systems} {S : Polylogarithm.Shape}
    {I : Type} [Fintype I] [DecidableEq I] {d₀ : ℕ} [HasFullValueGroup]
    {b : RegisterMatch.Layout Z S I d₀} {i : S.Q} {C : b.shape.Code}
    [OperatorBounds] {Lf : Lifts h d} {i₀ : ℕ} {P : ℕ} [NeZero P] {β : ChargeScale ℕ}
    {s : ℕ → Side} {p : ∀ j, NonarchimedeanPrice ℂ (β.t j)} {Xc : Type} [PseudoMetricSpace Xc]
    {Rg : Ingress Z K h d} {nr lp : ℕ} {τp : ℕ → ℕ} {L : Type}
    (F : LeafRows Lf i₀ b K C i P β s p Xc Rg nr lp τp L), F.AtFees f K₁

end

/-- Select the rate before the register tests. For each j take a common
upper bound on the finite range of the four-term costs in `Covers`,
then apply `LeafRows.receiver_gates` to the run and the three estimates
in `AtFees`. In the empty case any nonnegative bound suffices. -/
theorem schedule_receiver {I : ℕ → Type} [∀ j, Finite (I j)]
    (fees : ∀ j, I j → ReceiverFees) :
    ∃ K₁ : ℕ → ℝ, ∀ j, 0 ≤ K₁ j ∧ ∀ i, (fees j i).Covers (K₁ j) := by
  let price (f : ReceiverFees) := 5 / 3 * (1 + 3 * f.ramp) + f.reset + (f.transfer + f.last)
  have bound (j : ℕ) : ∃ r : ℝ, 0 ≤ r ∧ ∀ i, price (fees j i) ≤ r := by
    obtain ⟨r, hr⟩ := ((Set.finite_range fun i => price (fees j i)).insert 0).bddAbove
    exact ⟨r, hr (Set.mem_insert _ _), fun i => hr (Set.mem_insert_of_mem _ ⟨i, rfl⟩)⟩
  choose K₁ pos fits using bound
  refine ⟨K₁, fun j => ⟨pos j, fun i => ⟨fits j i, ?_⟩⟩⟩
  intro h d K Z S J _ _ d₀ _ b i' C _ Lf i₀ P _ β s p Xc _ Rg nr lp τp L F
  intro last transfer T first second ρ data
  exact F.receiver_gates last transfer T first second data.same data.pos data.values
    data.ramp data.reset data.lastGate data.transferGate (fits j i)

end
end SectionConjecture.LogBound.MarkedWindows
