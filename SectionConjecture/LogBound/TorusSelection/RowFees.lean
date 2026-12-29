import SectionConjecture.LogBound.TorusSelection.ScheduleFinite

/-!
# Receiver tests may depend on the row

Take the four upper bounds separately before the schedule. A different
member of the finite family may then supply the estimates on each row.
This does not require a common maximizing index or an inhabited family.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.WireDecay

noncomputable section

open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation Schanuel.Pairing Schanuel.ShiftedLattice
open PadicSchanuel.LocalWeights PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open Schanuel.Window (belt rack aisle)
open OAI.Analysis
open Volume (Decay)
open Filter ValuedAction WireTensor ValuedReading
open ValuedScan (cutAt scan)
open scoped Classical Kronecker ValuedScan

variable [HasFullValueGroup] {ι : Type} {W : ValuedEnvironment ι}
  {R S : Reg ι} [ValuedLatticeLaws]
  {a b d : ℝ}

open PadicSchanuel.LatticeGeometry

omit [ValuedLatticeLaws] in
private theorem within_le {T : Gate W R} (h : Within T a) (le : a ≤ b) :
    Within T b := by
  have exp (j : ι) : Real.exp (a / W.t j) ≤ Real.exp (b / W.t j) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right le (W.t_pos j).le)
  exact ⟨h.1.mono fun j hj u v => (hj u v).trans (exp j),
    h.2.mono fun j hj u v => (hj u v).trans (exp j)⟩

end
end SectionConjecture.LogBound.WireDecay

namespace SectionConjecture.LogBound.MarkedWindows

noncomputable section
open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid ValuedLattice DigitWindows Groups
open scoped Alphabet
open Filter Topology
open Flags DigitBlocks ScalarCopy Ranks Realization

namespace ReceiverFees

variable {J : Type} [Finite J]

private theorem upper (f : J → ℝ) : ∃ b, ∀ j, f j ≤ b := by
  obtain ⟨b, hb⟩ := (Set.finite_range f).bddAbove
  exact ⟨b, fun j => hb (Set.mem_range_self j)⟩

/-- One upper bound per component of the receiver fee. -/
def envelope (f : J → ReceiverFees) : ReceiverFees where
  ramp := (upper fun j => (f j).ramp).choose
  reset := (upper fun j => (f j).reset).choose
  last := (upper fun j => (f j).last).choose
  transfer := (upper fun j => (f j).transfer).choose

/-- Every template is dominated in all four components. -/
theorem le_envelope (f : J → ReceiverFees) (j : J) :
    (f j).ramp ≤ (envelope f).ramp ∧ (f j).reset ≤ (envelope f).reset ∧
    (f j).last ≤ (envelope f).last ∧ (f j).transfer ≤ (envelope f).transfer :=
  ⟨(upper fun i => (f i).ramp).choose_spec j, (upper fun i => (f i).reset).choose_spec j,
   (upper fun i => (f i).last).choose_spec j, (upper fun i => (f i).transfer).choose_spec j⟩

end ReceiverFees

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

variable {J : Type}

/-- For each row the actual ramp, reset and two outgoing gates
are covered by one member of the fixed family for that row. -/
structure LeafRows.RowFees
    (last transfer : ∀ z, Gate W₀ (active (F.rows z).run))
    (T : Fin F.M → ℕ → ScalarRun.Toward b K C i)
    (first second : Fin F.M → ℕ → ℕ+) (ρ : ℝ) (f : J → ReceiverFees) : Prop where
  same : ∀ z, (F.rows z).run =
    ScalarRun.cloud (fun k => (T z k).run) τp lp (first z) (second z)
  pos : 0 < ρ
  values : ∀ z, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ k in β.U,
    (∀ a, |Real.log (ν ((T z k).final.start a).val)| ≤ B) ∧
    |Real.log (ν (T z k).u₀.val)| ≤ B
  paid : ∀ z, ∃ j,
    (∀ᶠ k in β.U, β.t k * ((T z k).D : ℝ) *
      OrderedBounds.size (T z k).u₀ ((T z k).final.start (T z k).a₀) ≤ ρ * (f j).ramp) ∧
    WireDecay.Within (F.resets z) (ρ * (f j).reset) ∧
    WireDecay.Within (last z) (ρ * (f j).last) ∧
    WireDecay.Within (transfer z) (ρ * (f j).transfer)

variable {F}

/-- Keep the actual gates, with the common fee chosen before the tests. -/
theorem LeafRows.RowFees.envelope [Finite J]
    {last transfer : ∀ z, Gate (β.envₚ s p) (active (F.rows z).run)}
    {T : Fin F.M → ℕ → ScalarRun.Toward b K C i}
    {first second : Fin F.M → ℕ → ℕ+} {ρ : ℝ} {fees₀ : J → ReceiverFees}
    (fees : F.RowFees last transfer T first second ρ fees₀) :
    F.RealizesFees last transfer T first second ρ (ReceiverFees.envelope fees₀) where
  same := fees.same
  pos := fees.pos
  values := fees.values
  ramp z := (fees.paid z).elim fun j hrow => hrow.1.mono fun _ hk => hk.trans
    (mul_le_mul_of_nonneg_left (ReceiverFees.le_envelope fees₀ j).1 fees.pos.le)
  reset z := (fees.paid z).elim fun j hrow => WireDecay.within_le hrow.2.1
    (mul_le_mul_of_nonneg_left (ReceiverFees.le_envelope fees₀ j).2.1 fees.pos.le)
  lastGate z := (fees.paid z).elim fun j hrow => WireDecay.within_le hrow.2.2.1
    (mul_le_mul_of_nonneg_left (ReceiverFees.le_envelope fees₀ j).2.2.1 fees.pos.le)
  transferGate z := (fees.paid z).elim fun j hrow => WireDecay.within_le hrow.2.2.2
    (mul_le_mul_of_nonneg_left (ReceiverFees.le_envelope fees₀ j).2.2.2 fees.pos.le)

end
end
end SectionConjecture.LogBound.MarkedWindows

namespace SectionConjecture.LogBound.TorusSelection.Coverage

open MarkedWindows

/-- Keep all the finite indices and replace only the receiver fee
at each level by the common upper bound for that level. -/
noncomputable def ScheduleTemplates.uniformFees (S : ScheduleTemplates) : ScheduleTemplates :=
  letI := S.testFinite
  { S with fees := fun j _ => ReceiverFees.envelope (S.fees j) }

/-- A second copy of each test pays exactly the H replay surcharge.
The ordinary tests retain their original terminal bounds. -/
def ScheduleTemplates.withH (S : ScheduleTemplates) : ScheduleTemplates :=
  letI := S.testFinite
  { S with
    Test := fun j => S.Test j ⊕ S.Test j
    testFinite := fun _ => inferInstance
    letters := fun j => Sum.elim (S.letters j) (S.letters j)
    terminal := fun j => Sum.elim (S.terminal j) (fun _ => 1)
    fees := fun j => Sum.elim (S.fees j) (S.fees j) }

/-- The new test uses exactly the same letters, and one unit of terminal room. -/
theorem ScheduleTemplates.h_room (S : ScheduleTemplates) (j : ℕ) (i : S.Test j) :
    S.withH.letters j (Sum.inr i) = S.letters j i ∧
    S.withH.terminal j (Sum.inr i) = 1 ∧ S.withH.fees j (Sum.inr i) = S.fees j i :=
  ⟨rfl, rfl, rfl⟩

/-- At the early booking use the H index for each mark.
The row argument to the common fee can be selected later. -/
noncomputable def stageBounds (S : ScheduleTemplates) : ScheduleTemplates :=
  S.uniformFees.withH

end SectionConjecture.LogBound.TorusSelection.Coverage
