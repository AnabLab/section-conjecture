import SectionConjecture.LogBound.MarkedWindows.LeafRows
import SectionConjecture.LogBound.OperandTests.Physical
import SectionConjecture.LogBound.JointPlan.Centres.FrameEnergy

/-!
# Receiver comparisons at the unpadded window length

Proof-PrescribedRows §§8–9. Install the five programs paid for by the marked rows
in the receiver slots of the issued physical tests. The arc permutation belongs
to the common geometric transport. The unpadded row enumeration and the copy
maps of the arithmetic tests stay fixed.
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

section Physical

variable {ℓ N n₀ p m j : ℕ} [Fact p.Prime] {σ : ℝ}
    {w₀ : Setup ℓ} {sel : ℕ → ℕ} {rs : (w₀.T.retain sel).experiment.Outcome}
    {c : Catalogue w₀} {L₀ : Lists p h d rs.cloud (rs.ok m)}
    {v₀ : ∀ i ν, Torus p (L₀.dim i ν)} {ν : Request h d} {copy : WindowCopies N n₀}

omit [OperatorBounds] in
/-- Equality of the physical receiver programs and of their signal scales
fixes the operands, including the two compiled endpoints. -/
theorem receiver_of_programs {z : Test} {pair : Pair c sel rs m j z N σ}
    (a : OperandTests.Physical copy pair L₀ v₀ ν)
    {n' P : ℕ} [NeZero P] {ρ : ℝ} (hn : 0 < n') (hρ : 0 < ρ)
    (A : Fin n' → Reverse.Local a.f a.g P) (hlen : n₀ = n') (hP : a.P = P)
    (hprog : HEq a.recv A) (hscale : pair.Rp = ρ) :
    HEq a.receiver (ValuedWindow.operands (fun k => (A k).forward) hn hρ) := by
  subst n' P ρ
  have h : a.recv = A := eq_of_heq hprog
  subst A
  rfl

/-- Receiver data at the prescribed operand positions. The length equality
lets a caller substitute the transport length for the original length while
retaining the same copy map and both physical programs. -/
def ReceiverFields {l : ℕ} (U : Test → Operands.{1} l) (σ : ℝ) (E : Test → ℝ) : Prop :=
  ∃ (G : Flags.Transport) (h : G.arc.n = l)
    (pt : ∀ z, OperandTests.Points ((h.symm ▸ U : Test → Operands.{1} G.arc.n) z)),
    (∀ z, (pt z).Close (OperandTests.compiled _) σ) ∧
    (∀ z, SignalReadings.Displays G z (pt z)) ∧
    ∀ z yy, dist (G.arc.atlas yy).cold (G.arc.reference z yy) ^ 2 = E z

omit [OperatorBounds] [HasFullValueGroup] in
private theorem ReceiverFields.congr {l l' : ℕ}
    {U : Test → Operands.{1} l} {V : Test → Operands.{1} l'} {E : Test → ℝ}
    (hl : l = l') (h : ∀ z, HEq (U z) (V z)) (hV : ReceiverFields V σ E) :
    ReceiverFields U σ E := by
  subst l'
  rw [show U = V from funext fun z => eq_of_heq (h z)]
  exact hV

open FlagReceivers

set_option maxHeartbeats 400000 in
include hq hw hi hd in
/-- The five receivers of the issued programs on a single population.
Use the energy identity of `JointPlan.Frame.energy_diagram` to pass from
the arc to the chosen presentation. At H the list already incorporates the
inverse of the fixed common-to-arc permutation. -/
theorem LeafRows.physical_receivers {D : Lifts h d} {i₀ : ℕ} {P : ℕ} [NeZero P]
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
    {pairs : ∀ z, Pair c sel rs m j z N σ}
    (physical : ∀ z, OperandTests.Physical copy (pairs z) L₀ v₀ ν)
    (B : ∀ z l, (F.rows l).Program (physical z).f (physical z).g)
    (hlen : n₀ = F.M * P) (hP : ∀ z, (physical z).P = P)
    (hprog : ∀ z, HEq (physical z).recv (relList F.rows F.order e z (B z) F.calculation))
    (hscale : ∀ z, (pairs z).Rp = ρ)
    (hpaid : ∀ z, Paid F.rows z (B z)
      (window (environment β g v s) (2 * (n + 4)) m₀ (k * ((k : ℝ) / 2) * t) β.step
        (TapDistances.step s (fun y => g.deluge.lift.up (v y)))) ρ σ) :
    ReceiverFields (fun z => (physical z).receiver) σ (fun z =>
      RaySizes.raw k ((k : ℝ) / 2) t (m + 4) *
      RaySizes.energy (Y.registers.reference z) (2 * (Y.s + 4))) := by
  refine ReceiverFields.congr
    (V := fun z => relOperands F.rows F.order e z (B z) F.calculation F.pos_card hρ) hlen
    (fun z => receiver_of_programs (physical z) F.pos_card hρ
      (relList F.rows F.order e z (B z) F.calculation) hlen (hP z) (hprog z) (hscale z)) ?_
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

end Physical

end
end SectionConjecture.LogBound.MarkedWindows
