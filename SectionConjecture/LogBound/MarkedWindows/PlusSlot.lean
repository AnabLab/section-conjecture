import SectionConjecture.LogBound.MarkedWindows.PositiveBelt

/-!
# One physical belt at the assigned tuple

The arithmetic inputs to the positive comparison at a fixed position.
The exact score and convergence are supplied by the lead rows and the
packet witness. The leaf and terminal equalities are only required at
the assigned tuple, which already includes every root of the sample.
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

variable (dir : Bool) (q : ℝ) (l : ℕ)
    (E : LocalPriceExtension p₀) (σ : L →+* ℂ_[p₀]) (x : J → ℂ_[p₀])
    {θ : ℝ} (Pr : NonarchimedeanPrice ℂ_[p₀] θ) (data : RowData J L)

/-- All gates are read on the same leg, after absorbing the transfer. -/
def PlusSlot : Prop :=
  ∃ (F : ValuedReading.Product W (active (rows (loc₀).1).run)) (hp : F.Plays)
      (U : D.α → Gate W ((belt P m₀).prod (active (rows (loc₀).1).run)))
      (hU : U D.pair.o = Gate.identity W _)
      (port : ∀ v, (active (rows (loc₀).1).run) v ≃ (F.wire v).gen.portLayout.port)
      (a : Placement D ((receiverProduct (P := P) (m := m₀) F).bank l).W.gen.portLayout J L)
      (last : Bool → (Block ((receiverProduct (P := P) (m := m₀) F).bank l).W.gen.portLayout J L)ˣ)
      (charge : (W).t l = θ),
    (B (loc₀).1).code = WireScan.compile hp (D.pair.sealed hρ false)
      (D.pair.sealed hρ true) hU ∧
    (∀ v, (F.wire v).Plain (port v)) ∧
    data = ((onBelt (m := m₀) F port (loc₀).2 l a last).sheet ρ (!dir)).data.rounded t δ ∧
    (∀ b habs hinv, (U b).matrix l = frozenUnit E σ x
      (receiverLeg (P := P) (m := m₀) F port l) (a.gates b) habs hinv) ∧
    (W).bell l = ⟨(W).t l, E.up (RowLaws.Parameters.atCharge Pr charge.symm), .east⟩ ∧
    ∀ b habs hinv, ScanReading.replicate (P * m₀ l)
      ((show Gate W (active (rows (loc₀).1).run) from (rec₀).T b).matrix l) =
      frozenUnit E σ x (receiverLeg (P := P) (m := m₀) F port l) (last b) habs hinv

variable {D hρ t δ rows B o e j c len k dir l E σ x Pr data}

set_option maxHeartbeats 400000 in
/-- Evaluate an issued slot when the witness supplies convergence. -/
theorem PlusSlot.positive
    (slot₀ : PlusSlot D hρ t δ rows B o e j c len k dir l E σ x Pr data)
    {N : ℕ} (slot : J → Fin N) (z : UnitGrid.Torus p₀ N)
    (conv : let r := data.mark true q
      let ok := fun A : (Block r.M J L)ˣ => AbsoluteM σ x A.val ∧ AbsoluteM σ x A.inv
      (∀ i, ok (r.gate i)) ∧ ok r.L₁ ∧ ok r.L₂)
    (scored : (data.mark true q).test.Scored (.frost .full) θ 0
      (E.ι ∘ frostScalars p₀ (data.mark true q).test.score θ)) :
    data.PositiveAt q .full E σ x (fun _ => 0) slot Pr z
      ((receiverObservation rows o e j grid₀ c len dir q l).plus k) := by
  obtain ⟨F, hp, U, hU, port, a, last, charge, code, plain, row, leaf, bell, terminal⟩ := slot₀
  refine positiveAt_belt D hρ t δ rows B o e j c len k hp U hU code dir q l port plain a last
    E σ x (fun _ => 0) slot z Pr data row ?_ ?_ charge bell ?_ scored
  · simpa only [pow_zero, mul_one] using conv
  · simpa only [pow_zero, mul_one] using leaf
  · simpa only [pow_zero, mul_one] using terminal

end
end SectionConjecture.LogBound.MarkedWindows
