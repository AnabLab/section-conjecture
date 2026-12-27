import SectionConjecture.LogBound.MarkedWindows.FrozenCost
import SectionConjecture.LogBound.MarkedWindows.GridReceiver
import SectionConjecture.LogBound.WireDecay.Window

/-!
# Tail control on the issued receiver list

Trmean 74–88 and trchoice 371–425. Read the same rounded program in
the matched order, keeping the relative gate on the reset side. The
clipping bound and the cost of the final gates are uniform in the
marking and the present.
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

variable (B : Design) (F : LeafRows Lf i₀ b K C i P β s p Xc Rg nr lp τp (B.I ⊕ B.J))
    {ρ τ e₁ d₁ : ℝ} (hρ : 0 < ρ)
    (w : FlagTemplateLaws (PriceSystem.frost β kd s p))
    (X : Fin F.M → Safe (β.frost kd)) (hx : ∀ z, (X z).Warm)
    (π : ∀ z i, (X z ◇ ampR (X z) B.q).toReg i ≃ active (F.rows z).run i)
    (hd : 0 < d₁) (he : 0 < e₁) (ht : ∀ z, (X z).rate * τ ^ 2 ≤ e₁ ^ 2)
    (hC : d₁ + e₁ ≤ ρ * B.C)
    (V : ∀ z : Fin F.M, (B.I ⊕ B.J) × Option (Slot B.q × List Bool) →
      Gate (β.envₚ s p) ((belt P (F.rows z).m).prod (active (F.rows z).run)))
    (last transfer : ∀ z, Gate (β.envₚ s p) (active (F.rows z).run))


open PriceRows FlagReceivers
local notation "A₀" => LeafRows.issuedProgram B F hρ w X hx π hd he ht hC V last transfer

variable (j : Test) (e : Equiv.Perm (Fin (F.M * P))) (pr : ℕ) (δ : ℝ)
    {C₁ H K₁ : ℝ} (pos : 0 < C₁)

set_option maxHeartbeats 500000 in
/-- The forward decay cover for the finite-place input of
`WindowPrograms.original_trials`, including both directed tails. -/
def LeafRows.FrozenCover : Prop :=
  ∀ {l P' : ℕ} [NeZero P'] (length : l = F.M * P) (width : P' = P),
    d₁ + e₁ ≤ ρ * C₁ →
    (∀ i, align pr δ (B.pair.radius ρ i) ≤ ρ * H) →
    (∀ z, ∃ a b d : ℝ,
      WireDecay.Within (WindowReindex.product ((F.calculation z).leftGate j) (F.resets z)) a ∧
      WireDecay.Within (last z) b ∧ WireDecay.Within (transfer z) d ∧
      a + (d + b) ≤ ρ * K₁) →
    ∀ k, WireDecay.Covered (WireDecay.decay pos H K₁) ρ
      ((alignLocal length width (relList F.rows F.order e j
        (fun z => (A₀ z).onGrid pr δ) F.calculation) k).forward)

set_option maxHeartbeats 600000 in
/-- The selected position uses the original compiled product, with
the inverse permutation of the positions at the arc test. -/
theorem LeafRows.frozen_cover :
    FrozenCover (H := H) (K₁ := K₁) B F hρ w X hx π hd he ht hC V last transfer j e pr δ pos := by
  intro l P' nz length width allow clip gates k
  subst l P'
  let z := (MarkedWindows.order F.order e j k).1
  let f := (MarkedWindows.order F.order e j k).2
  obtain ⟨a, b, d, h₀, h₁, h₂, room⟩ := gates z
  have rate := (templates_rate s p w (hx z) hd he (ht z) allow B.q).reindex s p (π z)
  exact WireDecay.window (T := ((A₀ z).relReceiver (F.calculation z) j).T)
    (V := B.copies (Gate.identity _ _) (V z)) (r := fun i => align pr δ (B.pair.radius ρ i))
    f hρ pos rate (alignTerm_sealed pr δ (B.pair.sealed hρ false))
    (alignTerm_sealed pr δ (B.pair.sealed hρ true)) rfl clip h₀ h₁
    (h₂.passive (rack (F.rows z).m)) room

end
end SectionConjecture.LogBound.MarkedWindows
