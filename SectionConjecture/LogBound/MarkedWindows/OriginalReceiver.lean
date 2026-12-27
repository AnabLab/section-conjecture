import SectionConjecture.LogBound.MarkedWindows.PhysicalReceiver

/-!
# Unpadded receiver readings of the issued programs

Trchoice 348–425. Present the original transport in the slot and
window types on the receiver side of the matched trials. The arc
uses the same relabelling as the signed observations.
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

attribute [local instance] Row.ne EndpointFlags.Paths.group

variable [OperatorBounds]
local instance : ValuedLatticeLaws := PadicSchanuel.ValuedLatticeTheory.holds.sound

open ArcCharts
open Schanuel.Circuit FlagTests TapCoordinates
open PeriodBounds.ExactCosts VolumeComparison Arith
open scoped EmbeddingLaw
open TestedSelection
open Polylogarithm FinalReturns
open Volume SignalReadings

local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {pr : ℕ} [Fact pr.Prime] {Dr : Roof qbar Set.univ}
    {β : ChargeScale ℕ} (g : PriceSelection.Fountain pr)
    (v : ∀ j, Warm (JointSampling.prime pr) (β.t j)) (s : ℕ → Side)
    {X : Type} [MetricSpace X] (R : Ingress Z K h d) (n : ℕ)

attribute [local instance] Operands.lattice Operands.book Operands.metric Operands.priced

local instance : Finite (diagram R n).registers.AB := inferInstanceAs (Finite (Register Z K))

variable (q : S.O → S.S → MonomialWeights S.Q)
    (w : S.O → I → MonomialWeights S.Q) (r : Z.inputs.α → MonomialWeights S.Q)
    (hq : ∀ o z, Independent i (q o z)) (hw : ∀ o z, Independent i (w o z))
    (hi : ∀ z, S.sel z ≠ i) (hd : S.D - 1 ≤ d₀)

open Planning Construction Hubs UnitGrid JointPlan

open FlagReceivers

section Alignment

variable {α : Type} {f g : Term α} {P P' l l' : ℕ} [NeZero P] [NeZero P']

/-- Keep the entire signed program when identifying the two lengths. -/
def alignLocal (length : l' = l) (width : P' = P)
    (recv : Fin l → Reverse.Local f g P) : Fin l' → Reverse.Local f g P' := by
  subst l' P'
  exact recv

omit [OperatorBounds] in
theorem alignLocal_eq (length : l' = l) (width : P' = P)
    (recv : Fin l → Reverse.Local f g P) : HEq (alignLocal length width recv) recv := by
  subst l' P'
  rfl

omit [OperatorBounds] in
private theorem alignLocal_operands (width : P' = P)
    (recv : Fin l → Reverse.Local f g P) (hn : 0 < l) {ρ : ℝ} (hρ : 0 < ρ) :
    ValuedWindow.operands (fun k => (alignLocal rfl width recv k).forward) hn hρ =
      ValuedWindow.operands (fun k => (recv k).forward) hn hρ := by
  subst P'
  rfl

end Alignment

variable {m : ℕ} {σ : ℝ}

set_option maxHeartbeats 400000 in
include hq hw hi hd in
/-- Pass the paid receiver rows directly to the input of
`WindowPrograms.original_trials`, retaining the original permutation. -/
theorem LeafRows.original_receivers {D : Lifts h d} {i₀ : ℕ} {P : ℕ} [NeZero P]
    {τ : ℕ → ℕ} {L : Type}
    (F : LeafRows D i₀ b K (tape b q w r) i P β s (fun j => g.deluge.lift.up (v j)) X R n
      (m + 4) τ L)
    (e : Equiv.Perm (Fin (F.M * P))) (Ls : FlagTests.Lease Dr (JointSampling.prime pr) trivial)
    (hv : ∀ᶠ j in β.U, v j ∈ Ls.good (β.step j) (β.t j))
    {m₀ t ρ : ℝ} {k : ℕ} (hm : 0 ≤ m₀) (hu : 0 ≤ k * ((k : ℝ) / 2) * t)
    (ht : ∀ j, β.step j = VolumeComparison.tick (τ j)) (hρ : 0 < ρ)
    (Y : Flags.Presentation)
    (hY : ∀ z, RaySizes.energy ((diagram R n).registers.reference z) (2 * (n + 4)) =
      RaySizes.energy (Y.registers.reference z) (2 * (Y.s + 4)))
    {α : Test → Type} {f g' : ∀ z, Term (α z)} (B : ∀ z l, (F.rows l).Program (f z) (g' z))
    {l : ℕ} {width : Test → ℕ} [∀ z, NeZero (width z)]
    (hlen : l = F.M * P) (hP : ∀ z, width z = P) (hn : 0 < l)
    (hpaid : ∀ z, Paid F.rows z (B z)
      (window (environment β g v s) (2 * (n + 4)) m₀ (k * ((k : ℝ) / 2) * t) β.step
        (TapDistances.step s (fun y => g.deluge.lift.up (v y)))) ρ σ) :
    ReceiverFields (fun z => ValuedWindow.operands
      (fun k => (alignLocal hlen (hP z) (relList F.rows F.order e z (B z) F.calculation) k).forward)
      hn hρ) σ (fun z =>
      RaySizes.raw k ((k : ℝ) / 2) t (m + 4) *
      RaySizes.energy (Y.registers.reference z) (2 * (Y.s + 4))) := by
  subst l
  have ht' : (fun z => ValuedWindow.operands
      (fun k => (alignLocal rfl (hP z) (relList F.rows F.order e z (B z) F.calculation) k).forward)
      hn hρ) = (fun z => relOperands F.rows F.order e z (B z) F.calculation F.pos_card hρ) :=
    funext fun z => alignLocal_operands (hP z) _ hn hρ
  rw [ht']
  obtain ⟨A, hA, _, hp, hc⟩ :=
    LeafRows.receive g v s R n q w r hq hw hi hd F e Ls hv hm hu ht
  refine ⟨Position.relTransport q w r hq hw hi hd F.pos_card (diagram R n) e A
    (population F.rows F.order) (relGates F.rows F.order F.calculation) hA, rfl,
    fun z => relPair F.rows F.order e z (B z) F.calculation F.pos_card hρ
      (window (environment β g v s) (2 * (n + 4)) m₀ (k * ((k : ℝ) / 2) * t) β.step
        (TapDistances.step s (fun y => g.deluge.lift.up (v y)))),
    fun z => (hp z (B z) hρ (hpaid z)).2, fun z => (hp z (B z) hρ (hpaid z)).1, ?_⟩
  intro z yy
  exact (hc z yy).trans (congrArg (RaySizes.raw k ((k : ℝ) / 2) t (m + 4) * ·) (hY z))

end
end SectionConjecture.LogBound.MarkedWindows
