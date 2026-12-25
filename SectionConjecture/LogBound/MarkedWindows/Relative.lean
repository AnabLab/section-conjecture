import SectionConjecture.LogBound.MarkedWindows.Receive
import SectionConjecture.LogBound.FlagReceivers.RelativeReceive

/-!
# The marked rows for the actual relative calculation

Lemma 22.1, Sections 21.7 and 23.8, with the actual relative calculation
(`EndpointFlags.Position.Relative`) in place of the additive products and the additive terminal
pair. `Row.Program.receiver` hardcodes `PhysicalWindows.leftGate` from the additive
calculation. Here a row carries one calculation on its sampled positions, with the retained
frequency, together with bounded gates on the active register (`Row.Calculation`). These are
the common product `Q` and the full arc gate `L` (the terminal gate after the arc product after
the moving change). They agree with the gates on the sampled positions in the order
`PhysicalWindows.order`, which places the retained frequency first.

These two agreements (`Row.Calculation.blocks_Q`, `Row.Calculation.blocks_L`) are hypotheses
here. Everything else follows from them:

* `Row.blocks_full`: `blocks_L` for a full gate `G' · P' · M` from separate agreements for the
  terminal gate and the arc product.
* `Row.Calculation.first`: the relative `PhysicalWindows.first`, by `WindowReindex.passive` and
  `Gate.commute`, on the arbitrary seed of the row.
* `Row.Program.relReceiver`: the receiver with `Row.Calculation.leftGate j` in place of
  `PhysicalWindows.leftGate`. It keeps `reset`, `last` and `transfer`, so `Program.left`,
  `Program.right` and `Program.second` apply unchanged.
* `relSame`, `relFirst`, `relPaid`: the measured pair is the scanned full-array pair, and the
  costs `Paid` (which involve only the compiled outputs) give `Close`, by `Local.first` in the
  same order `order o e j`.
* `relReceive`: the analogue of `receive` for the actual relative transport
  `Position.relTransport` of the population, with the displays, the closeness of the receiver
  points and the ray sizes for one atlas.
-/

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
attribute [local instance] TorusCovariance.Run.fin TorusCovariance.Run.dec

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

section Rows

variable [OperatorBounds] {ι : Type} {β : ChargeScale ι} {s : ι → Side}
    {p : ∀ j, NonarchimedeanPrice ℂ (β.t j)}
    {X : Type} [PseudoMetricSpace X] {P : ℕ} [NeZero P]

local notation "W" => β.envₚ s p

namespace Row

attribute [local instance] ne

/-- **The actual relative calculation on a marked row.** One calculation on the sampled
positions, which share the register with the retained frequency, the paths and the cost: the
gates `rackP`, `rackQ`, `rackG` of `EndpointFlags.Position.Relative` with its square and the
collection of `rackG`. Bounded gates on the active register: the common product `activeQ` and the
full arc gate `activeL`.

The fields `blocks_Q` and `blocks_L` are hypotheses: eventually, in the order
`PhysicalWindows.order` with the retained frequency first, the matrices of `rackQ` and of
`rackG · rackP · M` are those of `activeQ` and `activeL` on the active factor. -/
structure Calculation (a : Row b K C i h d P (β.envₚ s p) X) where
  /-- The product on the arc of the sampled positions, after the moving change. -/
  rackP : Gate W ((family a.run a.m).labels.prod (family a.run a.m).sweep.modes)
  /-- The product on the common side of the sampled positions. -/
  rackQ : Gate W ((family a.run a.m).labels.prod (family a.run a.m).sweep.modes)
  /-- The terminal gate of the sampled positions. -/
  rackG : Gate W ((family a.run a.m).labels.prod (family a.run a.m).sweep.modes)
  square : ∀ᶠ k in (β.envₚ s p).U,
    rackP.mat k * (Cloud.input (PhysicalWindows.paths a.m a.paths) W).mat k =
    (Cloud.shared (PhysicalWindows.paths a.m a.paths) W).mat k * rackQ.mat k
  collects : (family a.run a.m).sweep.Collects W rackG.mat
  collects_inverse : (family a.run a.m).sweep.Collects W rackG.inverse.mat
  /-- The common product on the active register. -/
  activeQ : Gate W (active a.run)
  /-- The full arc gate on the active register: the terminal gate after the arc product after
  the moving change. -/
  activeL : Gate W (active a.run)
  /-- Hypothesis: the common product of the sampled positions is `activeQ` on the active
  factor. -/
  blocks_Q : ∀ᶠ j in β.U,
    Blocks (PhysicalWindows.order a.run a.m j) (rackQ.mat j) (activeQ.mat j)
  /-- Hypothesis: the full arc gate of the sampled positions is `activeL` on the active
  factor. -/
  blocks_L : ∀ᶠ j in β.U, Blocks (PhysicalWindows.order a.run a.m j)
    (rackG.mat j * (rackP.mat j * (Cloud.input (PhysicalWindows.paths a.m a.paths) W).mat j))
    (activeL.mat j)

/-- The hypothesis `blocks_L` for a full arc gate `G' · P' · M` on the active register, from the
same agreement for the terminal gate and for the arc product separately. The moving change `M`
does not see the retained frequency. -/
theorem blocks_full {a : Row b K C i h d P (β.envₚ s p) X}
    {rG rP : Gate W ((family a.run a.m).labels.prod (family a.run a.m).sweep.modes)}
    {G' P' : Gate W (active a.run)}
    (hG : ∀ᶠ j in β.U, Blocks (PhysicalWindows.order a.run a.m j) (rG.mat j) (G'.mat j))
    (hP : ∀ᶠ j in β.U, Blocks (PhysicalWindows.order a.run a.m j) (rP.mat j) (P'.mat j)) :
    ∀ᶠ j in β.U, Blocks (PhysicalWindows.order a.run a.m j)
      (rG.mat j * (rP.mat j * (Cloud.input (PhysicalWindows.paths a.m a.paths) W).mat j))
      ((WindowReindex.product G' (WindowReindex.product P' (Cloud.input a.paths W))).mat j) := by
  filter_upwards [hG, hP] with j hg hp
  exact hg.mul (hp.mul (WindowReindex.perm (N := a.run.sweep.modes j)
    (PhysicalWindows.paths a.m a.paths j).input (a.paths j).input
    (PhysicalWindows.inputs a.m a.paths j)))

namespace Calculation

variable {a : Row b K C i h d P (β.envₚ s p) X} (c : a.Calculation)

/-- The calculation at each sampled position. -/
def relative (k : Fin P) : (a.position k).Relative where
  P := c.rackP
  Q := c.rackQ
  G := c.rackG
  square := c.square
  collects := c.collects
  collects_inverse := c.collects_inverse

/-- Keep the full arc gate precisely at H. -/
def leftGate (j : Test) : Gate W (active a.run) :=
  if j = .H then c.activeL else c.activeQ

/-- The common point of the sampled calculation, in the receiving register. -/
theorem place_common (z : (family a.run a.m).space W) :
    PhysicalWindows.place a.run a.m s p (c.rackQ.act z) =
      (c.activeQ.passive (rack a.m)).act (PhysicalWindows.place a.run a.m s p z) :=
  WindowReindex.passive s p (rack a.m) (PhysicalWindows.order a.run a.m) c.rackQ c.activeQ
    c.blocks_Q z

/-- The full arc point of the sampled calculation, in the receiving register. -/
theorem place_arc (z : (family a.run a.m).space W) :
    PhysicalWindows.place a.run a.m s p
        (c.rackG.act (c.rackP.act ((Cloud.input (PhysicalWindows.paths a.m a.paths) W).act z))) =
      (c.activeL.passive (rack a.m)).act (PhysicalWindows.place a.run a.m s p z) := by
  rw [← WindowReindex.action c.rackP, ← WindowReindex.action c.rackG]
  exact WindowReindex.passive s p (rack a.m) (PhysicalWindows.order a.run a.m)
    (WindowReindex.product c.rackG
      (WindowReindex.product c.rackP (Cloud.input (PhysicalWindows.paths a.m a.paths) W)))
    c.activeL c.blocks_L z

/-- **The relative `PhysicalWindows.first`.** For each test the actual relative calculation at
a sampled position is a scan of the seed of the row after one fixed full gate. -/
theorem first (k : Fin P) (j : Test) :
    PhysicalWindows.place a.run a.m s p
        (FlagReceivers.relCalculation (a.position k) (c.relative k) j) =
      scan k (((c.leftGate j).passive (belt P a.m)).act a.seed) := by
  rw [Gate.commute, leftGate, FlagReceivers.relCalculation]
  by_cases hj : j = .H
  · rw [ite_eq_left hj, ite_eq_left hj]
    exact (c.place_arc _).trans (congrArg _ (IsometryEquiv.apply_symm_apply _ _))
  · rw [ite_eq_right hj, ite_eq_right hj]
    exact (c.place_common _).trans (congrArg _ (IsometryEquiv.apply_symm_apply _ _))

end Calculation

namespace Program

variable {α : Type} {u v : Term α}
    {a : Row b K C i h d P (β.envₚ s p) X} (A : a.Program u v) (c : a.Calculation)
    (j : Test)

/-- The receiver of the actual relative calculation: the first gate is the position-specific
reset followed by the full gate of the calculation (`WindowReindex.product` performs its second
argument first); the last gate and the transfer are those of the program. -/
def relReceiver : WindowErrors.Local u v P where
  ι := ι
  «W» := W
  X := active a.run
  m := a.m
  A := A.code
  T
    | false => WindowReindex.product (c.leftGate j) A.reset
    | true => A.last
  Q _ := A.transfer.passive (rack a.m)

/-- The common and arc operands are produced by the same sampled row, with the actual relative
calculation. -/
theorem relFirst (k : Fin P) :
    PhysicalWindows.place a.run a.m s p
        (FlagReceivers.relCalculation (a.position k) (c.relative k) j) =
      (A.relReceiver c j).left A.left k := by
  refine (c.first k j).trans ?_
  change _ = scan k (((WindowReindex.product (c.leftGate j) A.reset).passive
    (belt P a.m)).act A.left)
  rw [WindowReindex.passive_product, left, cancel]

/-- The transfer to the present is that of `receiver`. -/
theorem relSecond (δ : EndpointFlags.Profile W) (hδ : ∀ r, (δ.schedule r).base = 0)
    (y : a.full)
    (hy : y.val = ValuedCenter.center (repeated a.m a.paths j δ P).rep.lat)
    (k : Fin P) (ht : TapPrices.Here (FlagReceivers.tap (a.position k) j δ)) :
    PhysicalWindows.place a.run a.m s p (TapPrices.realize (FlagReceivers.tap (a.position k) j δ)) =
      (A.relReceiver c j).right (A.right y) k :=
  A.second j δ hδ y hy k ht

end Program

end Row

open FlagReceivers Volume WindowErrors
attribute [local instance] Row.ne Operands.lattice Operands.book Operands.metric Operands.priced

variable {n r : ℕ} {α : Type} {u v : Term α} {R σ : ℝ}
    (a : Fin r → Row b K C i h d P (β.envₚ s p) X)
    (o : Fin n ≃ Fin r × Fin P) (e : Equiv.Perm (Fin n)) (j : Test)
    (A : ∀ t, (a t).Program u v) (c : ∀ t, (a t).Calculation)
    (hn : 0 < n) (hR : 0 < R)

/-- The actual relative calculation at every position of the population. -/
def relGates (k : Fin n) : (population a o k).Relative :=
  (c (o k).1).relative (o k).2

/-- The finite list of the relative receivers. -/
def relList (k : Fin n) :=
  Local.list (fun t => (A t).relReceiver (c t) j) (order o e j) k

/-- Operands in the actual registers of the relative list. -/
def relOperands := ValuedWindow.operands (fun k => (relList a o e j A c k).forward) hn hR

/-- Place a measured position in its corresponding arithmetic register. -/
def relLocate (k : Fin n) :
    (population a o (FlagReceivers.slot e j k)).run.space W ≃ᵢ
      (relOperands a o e j A c hn hR).X k :=
  PhysicalWindows.place (a (order o e j k).1).run (a (order o e j k).1).m s p

/-- Raw pair of the actual relative calculation on these registers. -/
def relPair (δ : EndpointFlags.Profile W) :=
  FlagReceivers.relPair j δ e (population a o) (relGates a o c) _ (relLocate a o e j A c hn hR)

variable (δ : EndpointFlags.Profile (β.envₚ s p)) (y : ∀ t, (a t).full)
    (hδ : ∀ z, (δ.schedule z).base = 0)
    (hy : ∀ t, (y t).val = ValuedCenter.center
      (repeated (a t).m (a t).paths j δ P).rep.lat)
    (ht : ∀ k, TapPrices.Here (tap (population a o k) j δ))
include hδ hy ht

/-- The measured relative pair is the scanned full-array pair of the relative receivers, in the
same order `order o e j`. -/
theorem relSame :
    relPair a o e j A c hn hR δ =
      Local.points (fun t => (A t).relReceiver (c t) j) (order o e j) hn hR
        (fun t => (A t).left) (fun t => (A t).right (y t)) := by
  refine congrArg₂ OperandTests.Points.mk ?_ ?_
  · exact funext fun k => (A (order o e j k).1).relFirst (c _) j (order o e j k).2
  · exact funext fun k => (A (order o e j k).1).relSecond (c _) j δ hδ _ (hy _)
      (order o e j k).2 (ht (FlagReceivers.slot e j k))

/-- The only error charged is that of the two full instructions on each marking. -/
theorem relFirst
    (h₁ : ∑ t, dist (A t).left (((A t).relReceiver (c t) j).output u) ^ 2 ≤ r * (σ * R) ^ 2)
    (h₂ : ∑ t, dist ((A t).right (y t)) (((A t).relReceiver (c t) j).output v) ^ 2 ≤
      r * (σ * R) ^ 2) :
    (relPair a o e j A c hn hR δ).Close (OperandTests.compiled _) σ := by
  rw [relSame a o e j A c hn hR δ y hδ hy ht]
  exact Local.first _ _ hn hR _ _ h₁ h₂

omit hy in
/-- **From the full costs to the two approximations on the relative pair.** The costs `Paid`
involve only the compiled outputs, which do not depend on the first gate. -/
theorem relPaid (hy : ∀ t, TapPrices.Here (repeated (a t).m (a t).paths j δ P).rep)
    (hp : Paid a j A δ R σ) :
    (relPair a o e j A c hn hR δ).Close (OperandTests.compiled _) σ :=
  relFirst a o e j A c hn hR δ (fun t => (a t).target j δ) hδ (fun t => (hy t).realized) ht
    hp.1 hp.2

end Rows

section Receive

open ArcCharts
open Schanuel.Circuit FlagTests TapCoordinates
open PeriodBounds.ExactCosts VolumeComparison Arith
open scoped EmbeddingLaw
open TestedSelection
open Polylogarithm FinalReturns
open Volume SignalReadings

local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {p : ℕ} [Fact p.Prime] {D : Roof qbar Set.univ}
    {β : ChargeScale ℕ} (g : PriceSelection.Fountain p)
    (v : ∀ j, Warm (JointSampling.prime p) (β.t j)) (s : ℕ → Side)
    {X : Type} [MetricSpace X] (R : Ingress Z K h d) (n : ℕ)

attribute [local instance] Operands.lattice Operands.book Operands.metric Operands.priced

local instance : Finite (diagram R n).registers.AB := inferInstanceAs (Finite (Register Z K))

variable (q : S.O → S.S → MonomialWeights S.Q)
    (w : S.O → I → MonomialWeights S.Q) (r : Z.inputs.α → MonomialWeights S.Q)
    (hq : ∀ o z, Independent i (q o z)) (hw : ∀ o z, Independent i (w o z))
    (hi : ∀ z, S.sel z ≠ i) (hd : S.D - 1 ≤ d₀)

attribute [local instance] Row.ne EndpointFlags.Paths.group

/-- **The anchors and the operand estimates refer to one atlas, for the actual relative
transport.** As in `receive`, with the actual relative calculation `c` on every row fixed
before the atlas: the displays of `Position.relTransport` of the population, the closeness of
the receiver points from the costs `Paid`, and the ray sizes. -/
theorem relReceive {N M P : ℕ} [NeZero P] (hn : 0 < N) (e : Equiv.Perm (Fin N))
    (a : Fin M → Row b K (tape b q w r) i h d P (environment β g v s) X)
    (c : ∀ z, (a z).Calculation)
    (o : Fin N ≃ Fin M × Fin P)
    (hs : ∀ z, ∀ᶠ k in β.U, ((a z).paths k).R = R ∧ ((a z).paths k).s = n ∧
      ((a z).paths k).c.path.root = ((a z).paths k).r.path.root)
    (L : FlagTests.Lease D (JointSampling.prime p) trivial)
    (hv : ∀ᶠ j in β.U, v j ∈ L.good (β.step j) (β.t j))
    {m k T t : ℝ} {l : ℕ} (hm : 0 ≤ m) (hu : 0 ≤ k * T * t)
    (τ : ℕ → ℕ) (ht : ∀ j, β.step j = VolumeComparison.tick (τ j))
    (hc : ∀ j, ∀ᶠ z in β.U, Fintype.card ((a j).run.data z).positions.α =
      pageLen (fun y => (τ y).succ) l z) :
    ∃ (A : Fin N → Flags.Atlas (diagram R n).registers.AB X (2 * (n + 4)))
      (hA : ∀ j, j ≠ .H → ∀ x,
        (population a o x).Tapped j ((A (e x)).ray ((diagram R n).registers.reference j))),
      let G := Position.relTransport q w r hq hw hi hd hn (diagram R n) e A (population a o)
        (relGates a o c) hA
      let δ := window (environment β g v s) (2 * (n + 4)) m (k * T * t) β.step
        (TapDistances.step s (fun z => g.deluge.lift.up (v z)))
      (∀ j x, ((a x).target j δ).val = ValuedCenter.center
        (PhysicalWindows.repeated (a x).m (a x).paths j δ P).rep.lat) ∧
      (∀ j {α : Type} {u w : Term α} (B : ∀ z, (a z).Program u w)
        {ρ σ : ℝ} (hρ : 0 < ρ), Paid a j B δ ρ σ →
          Displays G j (relPair a o e j B c hn hρ δ) ∧
          (relPair a o e j B c hn hρ δ).Close (OperandTests.compiled _) σ) ∧
      ∀ j x, dist (G.arc.atlas x).cold (G.arc.reference j x) ^ 2 =
        RaySizes.raw k T t l * RaySizes.energy ((diagram R n).registers.reference j)
          (2 * (n + 4)) := by
  obtain ⟨A, hA, he, hp, hu'⟩ := FlagReceivers.relReceive g v s R n q w r hq hw hi hd
    hn e (population a o) (relGates a o c) (fun x => hs (o x).1) L hv hm hu τ ht
    (fun x => hc (o x).1)
  obtain ⟨hl, templates⟩ := TestedSelection.laws β g v L s hv
  have hl' := TapTemplates.laced (C := system β g v s) (fun _ _ => trivial) hl
  have ref := fun j x => (a x).reference R n (hs x) hl' templates hm hu τ ht (hc x) j
  refine ⟨A, hA, fun j x => (ref j x).realized, ?_, hu'⟩
  intro j α u w B ρ σ hρ hB
  exact ⟨hp j _ (relLocate a o e j B c hn hρ),
    relPaid a o e j B c hn hρ _ (fun _ => rfl) (he j) (ref j) hB⟩

end Receive

end
end SectionConjecture.LogBound.MarkedWindows
