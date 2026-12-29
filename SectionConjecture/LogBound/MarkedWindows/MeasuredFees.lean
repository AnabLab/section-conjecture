import SectionConjecture.LogBound.MarkedWindows.MeasuredH
import SectionConjecture.LogBound.TorusSelection.RowFees

/-!
# Fees at the original H ordinals

Read all four inequalities from a single booking per mark.
Different marks may use different entries of the schedule.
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

variable {marks : ℕ} (count : Fintype.card (Lf.Γ i₀) * c.val = marks)
  (ρ : ℝ)
  (δ : EndpointFlags.Profile (β.envₚ s p))
  (read : ∀ z : Fin marks, ArcEvaluation
    ((ofMarkings (D := Lf) (i₀ := i₀) c.val c.property M E chart).rows (Fin.cast count.symm z)))


variable {M E chart A count ρ δ read}

/-- Use the original scheduled index of each arc position to bound
its own four costs. The common fee can now be taken by
`LeafRows.RowFees.envelope` before any tests of the receiver. -/
theorem MeasuredH.rowFees {J : Type} {fees : J → ReceiverFees}
    {test : Fin marks → J}
    (m : MeasuredH M E chart A count (fun z => fees (test z)) ρ δ read) :
    (F₀).RowFees (fun z => (A z).last) (fun z => (A z).transfer)
      (fun z => (read (Fin.cast count z)).toward)
      (fun z => (M ((F₀).index z).1 ((F₀).index z).2).first)
      (fun z => (M ((F₀).index z).1 ((F₀).index z).2).second) ρ fees := by
  cases count
  refine ⟨fun z => m.cloud z, m.pos, fun z => m.values z, ?_⟩
  intro z
  refine ⟨test z, m.ramp z, ?_, ?_, ?_⟩
  · have h := m.hr z
    rw [← m.marking z] at h
    exact h
  · have h := m.hl z
    rw [← m.last z] at h
    exact h
  · have h := m.ht z
    rw [← m.transfer z] at h
    exact h

/-- The gate hypothesis of `LeafRows.shared_cover` at the measured H
test. The common fee is chosen on the finite family, so the positions
may use different tests. Compare the reset before folding the transfer
into the last gate. -/
theorem MeasuredH.gates {J : Type} [Finite J] {fees : J → ReceiverFees}
    {test : Fin marks → J} {K₁ : ℝ}
    (m : MeasuredH M E chart A count (fun z => fees (test z)) ρ δ read)
    (budget : (ReceiverFees.envelope fees).Covers K₁) :
    ∀ z, ∃ a b d : ℝ,
      WireDecay.Within (WindowReindex.product (((F₀).calculation z).leftGate .H)
        (A z).reset) a ∧
      WireDecay.Within (A z).last b ∧ WireDecay.Within (A z).transfer d ∧
        a + (d + b) ≤ ρ * K₁ := by
  cases count
  intro z
  have hr : (A z).reset = (F₀).resets z := (m.reset z).trans (m.marking z).symm
  rw [hr]
  exact budget.2 (F₀) _ _ _ _ _ _ m.rowFees.envelope .H z

open TorusSelection.Coverage

/-- Apply the gate estimate to the stage schedule. The terminal copy
has the same receiver fee as its original index. Use the envelope of
the original family, even if an ordinal selected the terminal copy. -/
theorem MeasuredH.scheduled_gates {S₀ : ScheduleTemplates} {j loss : ℕ} {band : ℝ}
    {bounds : ScheduleBounds} (ok : ScheduleOK (stageBounds S₀) loss band bounds)
    (test : Fin marks → S₀.withH.Test j)
    (m : MeasuredH M E chart A count (fun z => S₀.withH.fees j (test z)) ρ δ read) :
    ∀ z, ∃ a b d : ℝ,
      WireDecay.Within (WindowReindex.product (((F₀).calculation z).leftGate .H)
        (A z).reset) a ∧
      WireDecay.Within (A z).last b ∧ WireDecay.Within (A z).transfer d ∧
        a + (d + b) ≤ ρ * bounds.receiver j := by
  letI := S₀.testFinite
  let atTest : Fin marks → S₀.Test j := fun z => Sum.elim id id (test z)
  have eq : (fun z => S₀.withH.fees j (test z)) = fun z => S₀.fees j (atTest z) := by
    funext z
    unfold atTest
    cases test z <;> rfl
  rw [eq] at m
  intro z
  have paid : (ReceiverFees.envelope (S₀.fees j)).Covers (bounds.receiver j) :=
    (ok.receiver j).2 (Sum.inl (atTest (Fin.cast count z)))
  exact MeasuredH.gates (test := atTest) m paid z

end LeafRows
end
end SectionConjecture.LogBound.MarkedWindows
