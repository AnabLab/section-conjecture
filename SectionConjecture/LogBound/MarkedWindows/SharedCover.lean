import SectionConjecture.LogBound.MarkedWindows.IssuedReceiver
import SectionConjecture.LogBound.MarkedWindows.GridReceiver
import SectionConjecture.LogBound.MarkedWindows.Transfer
import SectionConjecture.LogBound.WireDecay.Composite
import SectionConjecture.LogBound.WireDecay.Window

/-!
# Decay of rounded receivers on one population

Trmean 74–88 and trchoice 371–425. Use the same physical rows on all five
tests, allowing each design its own alphabet and reset. Absorb the transfer
in the last gate before taking the grid reading.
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

open OperandLetters

open VolumeComparison

variable (B : Design) (F : LeafRows Lf i₀ b K C i P β s p Xc Rg nr lp τp L)
    {ρ τ e₁ d₁ : ℝ} (hρ : 0 < ρ)
    (w : FlagTemplateLaws (PriceSystem.frost β kd s p))
    (X : Fin F.M → Safe (β.frost kd)) (hx : ∀ z, (X z).Warm)
    (π : ∀ z i, (X z ◇ ampR (X z) B.q).toReg i ≃ active (F.rows z).run i)
    (hd : 0 < d₁) (he : 0 < e₁) (ht : ∀ z, (X z).rate * τ ^ 2 ≤ e₁ ^ 2)
    (hC : d₁ + e₁ ≤ ρ * B.C)
    (V : ∀ z : Fin F.M, (B.I ⊕ B.J) × Option (Slot B.q × List Bool) →
      Gate (β.envₚ s p) ((belt P (F.rows z).m).prod (active (F.rows z).run)))
    (A : ∀ z, (F.rows z).Program (B.pair.term ρ false) (B.pair.term ρ true))

open PriceRows FlagReceivers

omit [OperatorBounds] in
private theorem within_identity (W : ValuedEnvironment ℕ) (Y : Reg ℕ) :
    WireDecay.Within (Gate.identity W Y) 0 := by
  constructor <;> refine .of_forall fun i => ?_ <;>
    simp only [Gate.mat, Gate.inverse, Gate.identity, zero_div, inv_one, Units.val_one] <;>
    exact MatrixHeight.LocalBound.one

variable (j : Test) (e : Equiv.Perm (Fin (F.M * P))) (pr : ℕ) (δ : ℝ)
    {C₁ H K₁ : ℝ} (pos : 0 < C₁)

set_option maxHeartbeats 400000 in
/-- The rounded list keeps the actual code and the actual reset of each
program. Its forward reading has both tails with the same uniform bound. -/
theorem LeafRows.shared_cover
    (code : ∀ z, (A z).code = GatedTrees.localCode B.pair hρ
      ((templates_rate s p w (hx z) hd he (ht z) hC B.q).reindex s p (π z))
      (B.copies (Gate.identity _ _) (V z)) rfl)
    {l P' : ℕ} [NeZero P'] (length : l = F.M * P) (width : P' = P)
    (allow : d₁ + e₁ ≤ ρ * C₁)
    (clip : ∀ i, align pr δ (B.pair.radius ρ i) ≤ ρ * H)
    (gates : ∀ z, ∃ a b d : ℝ,
      WireDecay.Within (WindowReindex.product ((F.calculation z).leftGate j) (A z).reset) a ∧
      WireDecay.Within (A z).last b ∧ WireDecay.Within (A z).transfer d ∧
      a + (d + b) ≤ ρ * K₁) :
    ∀ k, WireDecay.Covered (WireDecay.decay pos H K₁) ρ
      ((alignLocal length width (relList F.rows F.order e j
        (fun z => (A z).untransfer.onGrid pr δ) F.calculation) k).forward) := by
  subst l P'
  intro k
  let z := (MarkedWindows.order F.order e j k).1
  let f := (MarkedWindows.order F.order e j k).2
  obtain ⟨a, b, d, h₀, h₁, h₂, room⟩ := gates z
  have rate := (templates_rate s p w (hx z) hd he (ht z) allow B.q).reindex s p (π z)
  have eq := code z
  change WireDecay.Covered _ ρ
    ((((A z).untransfer.onGrid pr δ).relReceiver (F.calculation z) j).entry f).forward
  generalize A z = U at eq h₀ h₁ h₂ ⊢
  obtain ⟨c, reset, last, transfer⟩ := U
  change c = _ at eq
  subst c
  exact WireDecay.window (T := fun i => if i then WindowReindex.product transfer last
      else WindowReindex.product ((F.calculation z).leftGate j) reset)
    (V := B.copies (Gate.identity _ _) (V z)) (r := fun i => align pr δ (B.pair.radius ρ i))
    f hρ pos rate (alignTerm_sealed pr δ (B.pair.sealed hρ false))
    (alignTerm_sealed pr δ (B.pair.sealed hρ true)) rfl clip h₀ (h₂.product h₁)
    ((within_identity _ _).passive (rack (F.rows z).m)) (by simpa only [zero_add] using room)

end
end SectionConjecture.LogBound.MarkedWindows
