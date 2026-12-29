import SectionConjecture.LogBound.MarkedWindows.LeafAssembly
import SectionConjecture.LogBound.MarkedWindows.TemplateIdentification
import SectionConjecture.LogBound.MarkedWindows.SharedCover
import SectionConjecture.LogBound.BoundaryCosts.PaidMarkings
import SectionConjecture.LogBound.TorusSelection.ScheduleReceiver

/-!
# The two operands and gates of a measured H marking

Trmark 269–301 and trwindow 114–116, 209–213. Compare each program
with the scheduled terms in its original ordinal before absorbing
the transfer. The terminal cutoffs, reset, last gate and transfer
belong to the same scalar runs. Prices concern the very same gates.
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

local instance : ValuedLatticeLaws := PadicSchanuel.ValuedLatticeTheory.holds.sound

variable {Lf : Lifts h d} {i₀ : ℕ} {P : ℕ} [NeZero P] {β : ChargeScale ℕ} {s : ℕ → Side}
    {p : ∀ j, NonarchimedeanPrice ℂ (β.t j)} {Xc : Type} [PseudoMetricSpace Xc]
    {Rg : Ingress Z K h d} {nr lp : ℕ} {τp : ℕ → ℕ} {L : Type} {kd : DenseValueField}


open LocalWeights.UltrametricAbsoluteValue
attribute [local instance] LeafMarking.ne

namespace LeafRows

variable {c : ℕ+} (M : Lf.Γ i₀ → Fin c → LeafMarking b K C i P β s p Rg nr lp τp L)
  (E : Bool → SignalTerms.Tree L)
  (chart : ∀ γ j, Fin P → (family (M γ j).run (M γ j).m).space (β.envₚ s p) ≃ᵢ Xc)

local notation "F₀" => ofMarkings (D := Lf) (i₀ := i₀) c.val c.property M E chart
local notation "W₀" => β.envₚ s p

variable {α : Type} {u v : Term α}
  (A : ∀ z, ((ofMarkings (D := Lf) (i₀ := i₀) c.val c.property M E chart).rows z).Program u v)

set_option genInjectivity false in
set_option genSizeOfSpec false in
/-- Data evaluated at one *original* arc ordinal. In the stage application
the gates are the evaluations of the installed reset and terminal schedule
and the change of reference. Both operands are in digit coordinates. -/
structure ArcEvaluation (a : Row b K C i h d P W₀ Xc) where
  toward : ℕ → ScalarRun.Toward b K C i
  reset : Gate W₀ (active a.run)
  last : Gate W₀ (active a.run)
  transfer : Gate W₀ (active a.run)
  left : a.full
  right : a.full

variable {marks : ℕ} (count : Fintype.card (Lf.Γ i₀) * c.val = marks)
  (fee : Fin marks → ReceiverFees) (ρ : ℝ)
  (δ : EndpointFlags.Profile (β.envₚ s p))
  (read : ∀ z : Fin marks, ArcEvaluation
    ((ofMarkings (D := Lf) (i₀ := i₀) c.val c.property M E chart).rows (Fin.cast count.symm z)))

/-- The flattened position and its original lift and ordinal. -/
theorem order_at (z : Fin marks) :
    (F₀).index (Fin.cast count.symm z) =
      Plant.index (Lf.Γ i₀) c (Fin.cast count.symm z) := rfl

local notation "slot₁" z:max => Fin.cast count.symm z
set_option quotPrecheck false in
local notation "mark₁" z:max => M ((F₀).index (slot₁ z)).1 ((F₀).index (slot₁ z)).2

/-- The measured H comparison on the original order. The indexed
readings and fees are supplied at the booked ordinals. The identities
involve the program before any change to its last two gates. -/
structure MeasuredH : Prop where
  pos : 0 < ρ
  runs : ∀ z k, (mark₁ z).runs k = ((read z).toward k).run
  reset : ∀ z, (A (slot₁ z)).reset = (read z).reset
  marking : ∀ z, (mark₁ z).reset = (read z).reset
  last : ∀ z, (A (slot₁ z)).last = (read z).last
  transfer : ∀ z, (A (slot₁ z)).transfer = (read z).transfer
  source : ∀ z, (read z).left = (mark₁ z).array E
  reference : ∀ z, (read z).right = (mark₁ z).array (fun _ => E true)
  target : ∀ z, ((F₀).rows (slot₁ z)).target .H δ =
    ((read z).transfer.passive (belt P (mark₁ z).m)).act
      (((read z).last.passive (belt P (mark₁ z).m)).act (read z).right)
  values : ∀ z, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ k in β.U,
    (∀ a, |Real.log (ν (((read z).toward k).final.start a).val)| ≤ B) ∧
    |Real.log (ν ((read z).toward k).u₀.val)| ≤ B
  ramp : ∀ z, ∀ᶠ k in β.U, β.t k * (((read z).toward k).D : ℝ) *
    OrderedBounds.size ((read z).toward k).u₀
      (((read z).toward k).final.start ((read z).toward k).a₀) ≤ ρ * (fee z).ramp
  hr : ∀ z, WireDecay.Within (read z).reset (ρ * (fee z).reset)
  hl : ∀ z, WireDecay.Within (read z).last (ρ * (fee z).last)
  ht : ∀ z, WireDecay.Within (read z).transfer (ρ * (fee z).transfer)


variable {M E chart A count fee ρ δ read}

/-- The cloud underlying the measurement uses the same two terminal
cutoffs and sequence of runs at the original ordinal. -/
theorem MeasuredH.cloud (m : MeasuredH M E chart A count fee ρ δ read)
    (z : Fin marks) :
    ((F₀).rows (slot₁ z)).run =
      ScalarRun.cloud (fun k => ((read z).toward k).run) τp lp
        (mark₁ z).first (mark₁ z).second := by
  rw [← funext (m.runs z)]
  rfl

/-- The selected arrays are the inputs of this program. This is a
comparison before the transfer is folded into the terminal gate. -/
theorem MeasuredH.operands (m : MeasuredH M E chart A count fee ρ δ read)
    (z : Fin marks) :
    (A (slot₁ z)).left = (read z).left ∧
    (A (slot₁ z)).right (((F₀).rows (slot₁ z)).target .H δ) = (read z).right := by
  constructor
  · rw [m.source]
    exact (F₀).left_rows (slot₁ z) _ ((m.reset z).trans (m.marking z).symm)
  · rw [m.target, ← m.transfer, ← m.last]
    exact Row.Program.right_eq _ _

/-- Apply the very same comparisons to the grid convention. -/
theorem MeasuredH.rounding_inputs (m : MeasuredH M E chart A count fee ρ δ read)
    (z : Fin marks) :
    (A (slot₁ z)).untransfer.left = (read z).left ∧
    (A (slot₁ z)).untransfer.right (((F₀).rows (slot₁ z)).target .H δ) = (read z).right :=
  ⟨(m.operands z).1, ((A _).untransfer_right _).trans (m.operands z).2⟩

end LeafRows
end
end SectionConjecture.LogBound.MarkedWindows
