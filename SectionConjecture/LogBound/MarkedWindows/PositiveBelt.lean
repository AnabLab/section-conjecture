import SectionConjecture.LogBound.MarkedWindows.ReceiverBelt
import SectionConjecture.LogBound.OperandSheets.BeltAbsolute
import SectionConjecture.LogBound.OperandSheets.BeltReading

/-!
# The positive price at a physical receiver window

Trmean 190–205 and trsync 165–176. Use the ordered position of the
actual observation, including the inverse permutation at H. Compare
the terminal gates after absorbing the transfer into the program.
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
local instance : ValuedLatticeLaws := PadicSchanuel.ValuedLatticeTheory.holds.sound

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

local notation "grid₀" => (fun z => Row.Program.onGrid (Row.Program.untransfer (B z)) t δ)
local notation "loc₀" => order o e j (Fin.cast len k)
local notation "m₀" => Row.m (rows (Prod.fst loc₀))
local notation "rec₀" =>
  Row.Program.relReceiver (Row.Program.untransfer (B (Prod.fst loc₀))) (c (Prod.fst loc₀)) j
local notation "W" => β.envₚ s p

set_option maxHeartbeats 400000 in
include hρ in
/-- The positive value of the issued receiver, at its own ordered position,
is a positive reading of the rounded belt sheet at the full tuple. -/
theorem positiveAt_belt
    {F : ValuedReading.Product W (active (rows (loc₀).1).run)}
    (hp : F.Plays)
    (U : D.α → Gate W ((belt P m₀).prod (active (rows (loc₀).1).run)))
    (hU : U D.pair.o = Gate.identity W _)
    (eq : (B (loc₀).1).code = WireScan.compile hp (D.pair.sealed hρ false)
      (D.pair.sealed hρ true) hU)
    (dir : Bool) (q : ℝ) (l : ℕ)
    (port : ∀ v, (active (rows (loc₀).1).run) v ≃ (F.wire v).gen.portLayout.port)
    (plain : ∀ v, (F.wire v).Plain (port v))
    (a : Placement D ((receiverProduct (P := P) (m := m₀) F).bank l).W.gen.portLayout J L)
    (last : Bool → (Block ((receiverProduct (P := P) (m := m₀) F).bank l).W.gen.portLayout J L)ˣ)
    (E : LocalPriceExtension p₀) (σ : L →+* ℂ_[p₀]) (x : J → ℂ_[p₀])
    (wind : J → ℕ) {N : ℕ} (slot : J → Fin N) (z : UnitGrid.Torus p₀ N)
    {θ : ℝ} (Pr : NonarchimedeanPrice ℂ_[p₀] θ)
    (data : RowData J L)
    (row : data = ((onBelt (m := m₀) F port (loc₀).2 l a last).sheet ρ (!dir)).data.rounded t δ)
    (conv : let r := data.mark true q
      let y := fun j => x j * ReceiverRows.restrict slot z j ^ wind j
      let ok := fun A : (Block r.M J L)ˣ => AbsoluteM σ y A.val ∧ AbsoluteM σ y A.inv
      (∀ i, ok (r.gate i)) ∧ ok r.L₁ ∧ ok r.L₂)
    (leaf : ∀ b habs hinv, (U b).matrix l = frozenUnit E σ
      (fun j => x j * ReceiverRows.restrict slot z j ^ wind j)
      (receiverLeg (P := P) (m := m₀) F port l) (a.gates b) habs hinv)
    (charge : (W).t l = θ)
    (bell : (W).bell l = ⟨(W).t l, E.up (RowLaws.Parameters.atCharge Pr charge.symm), .east⟩)
    (hT : ∀ b habs hinv, ScanReading.replicate (P * m₀ l)
      ((show Gate W (active (rows (loc₀).1).run) from (rec₀).T b).matrix l) =
      frozenUnit E σ (fun j => x j * ReceiverRows.restrict slot z j ^ wind j)
      (receiverLeg (P := P) (m := m₀) F port l) (last b) habs hinv)
    (scored : (data.mark true q).test.Scored (.frost .full) θ 0
      (E.ι ∘ frostScalars p₀ (data.mark true q).test.score θ)) :
    data.PositiveAt q .full E σ x wind slot Pr z
      ((receiverObservation rows o e j grid₀ c len dir q l).plus k) := by
  refine positiveAt_of_hub q data E σ x wind slot z Pr scored ?_
  obtain ⟨atoms, ends⟩ := belt_absolute (q := q) row conv
  subst data
  have hpos := positive_belt D hρ t δ rows B o e j c len k hp U hU eq dir q l
  exact hpos.2.trans (belt_plus D hρ hp U hU t δ (!dir) port plain (loc₀).2 l
    a last q E σ x wind slot z Pr (fun b => (atoms b).1) (fun b => (atoms b).2)
    (fun b => leaf b _ _) charge bell (rec₀).T _ hpos.1
    (fun b => (ends b).1) (fun b => (ends b).2) (fun b => hT b _ _) scored)

include hρ in
/-- The negative comparison at the ordered position uses precisely
the lead sheet required for the positive comparison. -/
theorem belt_observations
    {F : ValuedReading.Product W (active (rows (loc₀).1).run)}
    (hp : F.Plays)
    (U : D.α → Gate W ((belt P m₀).prod (active (rows (loc₀).1).run)))
    (hU : U D.pair.o = Gate.identity W _)
    (eq : (B (loc₀).1).code = WireScan.compile hp (D.pair.sealed hρ false)
      (D.pair.sealed hρ true) hU)
    (dir : Bool) (q : ℝ) (l : ℕ)
    (port : ∀ v, (active (rows (loc₀).1).run) v ≃ (F.wire v).gen.portLayout.port)
    (plain : ∀ v, (F.wire v).Plain (port v))
    (a : ∀ v, Placement D ((receiverProduct (P := P) (m := m₀) F).bank v).W.gen.portLayout J L)
    (last : ∀ v, Bool →
      (Block ((receiverProduct (P := P) (m := m₀) F).bank v).W.gen.portLayout J L)ˣ) :
    let read := beltReading D hρ hp U hU t δ dir port plain (loc₀).2 a last
      (fun b => (rec₀).T (if b then dir else !dir))
    (read.rows l).data =
      ((onBelt (m := m₀) F port (loc₀).2 l (a l) (last l)).sheet ρ (!dir)).data.rounded t δ ∧
    internalObservation rows grid₀ dir q l (loc₀) = read.reading.minus q l := by
  intro read
  exact ⟨beltReading_rows D hρ hp U hU t δ dir port plain (loc₀).2 a last _ l,
    (internal_belt D hρ t δ rows B (loc₀) hp U hU eq dir q l).trans
      (beltReading_minus D hρ hp U hU t δ dir port plain (loc₀).2 a last _ q l)⟩

end
end SectionConjecture.LogBound.MarkedWindows
