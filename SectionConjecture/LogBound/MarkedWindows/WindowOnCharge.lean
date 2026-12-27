import SectionConjecture.LogBound.PriceChange.BeltNegative
import SectionConjecture.LogBound.PriceChange.ValuedGrid
import SectionConjecture.LogBound.MarkedWindows.PlusSlot
import SectionConjecture.LogBound.TorusLevels.MatchedGates

/-!
# Two H readings from a single assigned tuple

Trchoice 407–425. Keep the physical product, its wire code and both
terminal matrices fixed. The common sheet shares the window and the
matched coordinates. Only the lead sheet tests the terminal actions.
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
open PhysicalWindows
open Schanuel.Pairing

attribute [local instance] Row.ne EndpointFlags.Paths.group

variable [OperatorBounds]
local instance oneSlotLaws : ValuedLatticeLaws := PadicSchanuel.ValuedLatticeTheory.holds.sound

open Volume
variable {β : ChargeScale ℕ} {s : ℕ → Side}
    {p : ∀ j, NonarchimedeanPrice ℂ (β.t j)}
    {X : Type} [PseudoMetricSpace X] {P : ℕ} [NeZero P]

open PriceRows OperandLetters OperandSheets
open VolumeComparison Puiseux Pivot FullRows

variable (D : Design) {ρ : ℝ} (hρ : 0 < ρ) (t : ℕ) (δ : ℝ)
    {n n' r : ℕ}
    (rows : Fin r → Row b K C i h d P (β.envₚ s p) X)
    (B : ∀ z, (rows z).Program (D.pair.term ρ false) (D.pair.term ρ true))
    (o : Fin n ≃ Fin r × Fin P) (e : Equiv.Perm (Fin n)) (j : Test)
    (c : ∀ z, (rows z).Calculation) (len : n' = n) (k : Fin n')
    {p₀ : ℕ} [Fact p₀.Prime] {J L : Type} [Fintype J] [Field L] [NumberField L]

local notation "loc₀" => order o e j (Fin.cast len k)
local notation "m₀" => Row.m (rows (Prod.fst loc₀))
local notation "rec₀" =>
  Row.Program.relReceiver (Row.Program.untransfer (B (Prod.fst loc₀))) (c (Prod.fst loc₀)) j
local notation "W" => β.envₚ s p

variable (dir : Bool) (l : ℕ)
    (E : LocalPriceExtension p₀) (σ : L →+* ℂ_[p₀]) (x : J → ℂ_[p₀])
    {θ : ℝ} (Pr : NonarchimedeanPrice ℂ_[p₀] θ) (data : RowData J L)

open PriceChange.FixedPorts
open VolumeComparison.PriceSelection

section Charge

variable {D hρ t δ rows B o e j c len k dir l E σ x Pr data}

/-- The charged sample is unchanged by the equality used by the lead price. -/
theorem PlusSlot.atCharge {θ' : ℝ}
    (ok : PlusSlot D hρ t δ rows B o e j c len k dir l E σ x Pr data)
    (chg : θ = θ') :
    PlusSlot D hρ t δ rows B o e j c len k dir l E σ x
      (RowLaws.Parameters.atCharge Pr chg) data := by
  subst θ'
  exact ok

end Charge

local notation "reg₁" => active (Row.run (rows (Prod.fst loc₀)))

set_option maxHeartbeats 400000 in
/-- Pull the charged comparison through the unique chosen layout.
The arithmetic window may have been indexed by a different width function. -/
theorem PlusSlot.of_window
    {F : ValuedReading.Product W (reg₁)} (hp : F.Plays)
    (U : D.α → Gate W ((belt P m₀).prod (reg₁)))
    (hU : U D.pair.o = Gate.identity W _)
    (code : (B (loc₀).1).code = WireScan.compile hp
      (D.pair.sealed hρ false) (D.pair.sealed hρ true) hU)
    (port : ∀ v, (reg₁) v ≃ (F.wire v).gen.portLayout.port)
    (plain : ∀ v, (F.wire v).Plain (port v))
    (m : ℕ → ℕ) [∀ i, NeZero (m i)] (hm : m₀ = m)
    (pp : Fin P) (pos : (loc₀).2 = pp)
    {A : Type} [Fintype A] {bank : Scored.Bank A}
    (a : OperandSheets.Window D bank J L)
    (layout : beltLayout (P := P) F port pp m l = BeltLayout.atWindow a)
    (row : data = (a.gridSheet t δ ρ dir).data)
    (charge : (W).t l = θ)
    (bell : (W).bell l = ⟨(W).t l, E.up (RowLaws.Parameters.atCharge Pr charge.symm), .east⟩)
    (leaf :
      let h := congrArg BeltLayout.M layout.symm
      let leg := (receiverLeg (P := P) (m := m) F port l).trans
        (Equiv.cast (congrArg PortLayout.port h.symm))
      ∀ i ha hi, cast (congrArg
        (fun w => (Matrix (Fin (P * w) × (reg₁) l) (Fin (P * w) × (reg₁) l) ℂ)ˣ)
        (congrFun hm l)) ((U i).matrix l) =
        frozenUnit E σ x leg (a.placement.gates i) ha hi)
    (last :
      let h := congrArg BeltLayout.M layout.symm
      let leg := (receiverLeg (P := P) (m := m) F port l).trans
        (Equiv.cast (congrArg PortLayout.port h.symm))
      ∀ i ha hi, ScanReading.replicate (P * m l) ((show Gate W reg₁ from (rec₀).T i).matrix l) =
        frozenUnit E σ x leg (a.last i) ha hi) :
    PlusSlot D hρ t δ rows B o e j c len k dir l E σ x Pr data := by
  subst pp
  subst m
  let h := congrArg BeltLayout.M layout.symm
  let leg := receiverLeg (P := P) (m := m₀) F port l
  refine ⟨F, hp, U, hU, port, BeltLayout.placement h a.placement,
    BeltLayout.terminal h a.last, charge, code, plain, ?_, ?_, bell, ?_⟩
  · refine row.trans ((SeedEstimates.ArchSlice.gridSheet_data_eq_round a t δ ρ dir).trans ?_)
    exact congrArg (fun r : RowData J L => r.rounded t δ)
      (BeltLayout.data_on_belt (n := m₀) F port (loc₀).2 l a layout ρ (!dir))
  · exact (BeltLayout.frozen_placement (D := D) E σ x
      (fun i => (U i).matrix l) h leg a.placement).mpr leaf
  · exact (BeltLayout.frozen_terminal E σ x h leg
      (fun i => ScanReading.replicate (P * m₀ l) ((show Gate W reg₁ from (rec₀).T i).matrix l)) a.last).mpr last

end
end SectionConjecture.LogBound.MarkedWindows

namespace SectionConjecture.LogBound.LocalSplitting.SuccessWitness

/-- Undo the receiver permutation at the physical image of the common index.
The order of the issued windows is the order of the successful witness. -/
theorem physical_window {p m n r : ℕ} [Fact p.Prime] (wit : SuccessWitness p m)
    [NeZero wit.windows] (o : Fin n ≃ Fin r × Fin wit.windows) (perm : Equiv.Perm (Fin n))
    (len : m = n) (v : Fin m)
    (reindex : perm (Fin.cast len v) = Fin.cast len (wit.lists.forward v))
    (window : (o (Fin.cast len v)).2 = (wit.oa v).2) :
    (MarkedWindows.order o perm .H (Fin.cast len (wit.lists.forward v))).2 =
        (wit.ob (wit.lists.forward v)).2 ∧
      (wit.ob (wit.lists.forward v)).2 = (wit.oa v).2 := by
  have same : (wit.ob (wit.lists.forward v)).2 = (wit.oa v).2 :=
    congrArg Prod.snd (wit.forward_position v)
  refine ⟨?_, same⟩
  change (o (FlagReceivers.slot perm .H (Fin.cast len (wit.lists.forward v)))).2 = _
  rw [← reindex, FlagReceivers.slot, ite_eq_left rfl, Equiv.symm_apply_apply]
  exact window.trans same.symm

end SectionConjecture.LogBound.LocalSplitting.SuccessWitness
