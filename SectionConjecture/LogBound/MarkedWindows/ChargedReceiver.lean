import SectionConjecture.LogBound.MarkedWindows.GridReceiver
import SectionConjecture.LogBound.MarkedWindows.Transfer
import SectionConjecture.LogBound.TestedSelection.Receiver

/-!
# The receiver bound at the measured charge

Trchoice 348–425. Use the price of this retained level, without
any further thinning. Apply the rounded comparison with the transfer
inside the last gate on every row of both signs.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.MarkedWindows

noncomputable section

open SAV IntermediateField Filter Topology
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV Marking AffinePackets Fibres SmallDivision
open Counterexample.Coordinates.Prepared

attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {dimension : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U dimension y} {c : x.Coordinates} {o : x.Original}
  {base : c.Prepared o.I.u} {f : base.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {B : Disk l.T ℂ_[p]} {W : Set (D.S → ℂ_[p])}
  {t ix : ℕ}

open MeasureTheory OAI.NumberTheory.Transcendence
open PeriodBounds PeriodBounds.ExactCosts VolumeComparison Arith ReceiverCost
open scoped EmbeddingLaw
open MarkedDraws
attribute [local instance] Packet.ground Packet.tower

open Marking Vertical AGp.Mark JointPlan PeriodBoxes Sampling Construction
attribute [local instance] Packet.positive

attribute [local instance] probability

variable [NumberField f.π.F] [Algebra f.π.F ℂ]

variable {d : ℕ} {Dr : Roof qbar Set.univ}

open RowLaws PadicSchanuel.LocalWeights VolumeComparison.PriceSelection

open RowAssembly ThermalSamples
local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds

open Schanuel.Presentation PriceRows
variable {pres : Prescription D} (day : Level r E B t d Dr pres ix)
  (sel : ℕ → ℕ) (u : (day.stage.T.retain sel).experiment.Outcome)
  (ν : Request (2 * f.π.a) d) (level : day.params.Λ)

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid ValuedLattice DigitWindows Groups
open scoped Alphabet
open Filter Topology
open Flags DigitBlocks ScalarCopy Ranks Realization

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

variable (pool : PriceSelection.Fountain p) (pair : ThermalSamples.Pair p Dr)
    (ht : StrictMono sel) (side : ℕ → Side)
    {X : Type} [MetricSpace X] (R : Ingress Z K (2 * f.π.a) d) (n : ℕ)

attribute [local instance] Operands.lattice Operands.book Operands.metric Operands.priced

local instance : Finite (diagram R n).registers.AB := inferInstanceAs (Finite (Register Z K))

variable (q : S.O → S.S → MonomialWeights S.Q)
    (w : S.O → I → MonomialWeights S.Q) (rq : Z.inputs.α → MonomialWeights S.Q)
    (hq : ∀ o z, Independent i (q o z)) (hw : ∀ o z, Independent i (w o z))
    (hi : ∀ z, S.sel z ≠ i) (hd : S.D - 1 ≤ d₀)

open Planning Construction Hubs UnitGrid JointPlan

open FlagReceivers

open SeedEstimates.ArchSlice.MarkedArray.Installation

variable {m : ℕ} {σ : ℝ}

local notation "β₀" => burn u.free (ht.comp u.asc) (day.params.positive level)
local notation "price₀" => cold day sel u ν level

set_option maxHeartbeats 400000 in
include hq hw hi hd in
/-- Use the local price on the retained day at every private phase.
The receiver already has the terminal transfer on its last gate. -/
theorem LeafRows.issued_receiver (equip : Equipped day pair)
    {lift : Lifts (2 * f.π.a) d} {i₀ : ℕ} {P : ℕ} [NeZero P]
    {L : Type}
    (F : LeafRows lift i₀ b K (tape b q w rq) i P (β₀) side (fun j => pool.deluge.lift.up ((price₀) j)) X R n
      (m + 4) (sel ∘ u.index) L)
    (e : Equiv.Perm (Fin (F.M * P)))
    {m₀ t : ℝ} (scale : ℕ → ℕ) (index : ℕ)
    (hm : 0 ≤ m₀) (hu : 0 ≤ scale index * ((scale index : ℝ) / 2) * t)
    {κ : ℝ} (scale_eq : (r.round.k ix : ℝ) = κ) (hσ : 0 < σ)
    (fr : JointPlan.Frame Z.shape (2 * f.π.a) d) (band ε : ℝ)
    (levels : n = (Z.shape.format band).levels ε)
    (length : K.len = (fr.common.band (scale index)).len)
    (order : Nat.card R.allowed = Nat.card (fr.common.view (scale index)).raw)
    {α : Test → Type} {f' g' : ∀ z, Term (α z)} (B : ∀ z l, (F.rows l).Program (f' z) (g' z))
    {l : ℕ} {width : Test → ℕ} [∀ z, NeZero (width z)]
    (hlen : l = F.M * P) (hP : ∀ z, width z = P) (hn : 0 < l) :
    let ρ := PeriodBounds.signal κ m
    let δ := gridMargin κ (σ / 4) (σ / 2) 0 m
    let Y := fr.presentation scale band ε index
    let k := scale index
    (∀ z, Paid F.rows z (B z)
      (window (environment β₀ pool price₀ side) (2 * (n + 4)) m₀ (k * ((k : ℝ) / 2) * t) (β₀).step
        (TapDistances.step (b := β₀) side (fun y => pool.deluge.lift.up ((price₀) y)))) ρ (3 * σ / 4)) →
    ReceiverFields (fun z => ValuedWindow.operands
      (fun k => (alignLocal hlen (hP z) (relList F.rows F.order e z
        (fun l => (B z l).untransfer.onGrid p δ) F.calculation) k).forward)
      hn (PriceRows.units (day.pkt.two (w := pres.w)) 0 m).R_pos) σ (fun z =>
      RaySizes.raw k ((k : ℝ) / 2) t (m + 4) *
      RaySizes.energy (Y.registers.reference z) (2 * (Y.s + 4))) := by
  subst κ
  intro ρ δ Y k pay
  refine LeafRows.grid_receiver (m := m) (σ := σ) (Dr := Dr) (β := β₀) pool price₀ side R n q w rq hq hw hi hd
    F e pair.loc ?_ scale index hm hu (fun _ => rfl) (day.pkt.two (w := pres.w))
    hσ fr band ε levels length order (fun z j => (B z j).untransfer) hlen hP hn ?_
  · filter_upwards [local_prices day sel u pair equip] with j hj
    exact hj ν level 0
  · intro z
    exact (paid_untransfer F.rows z (B z) _).mpr (pay z)

end
end SectionConjecture.LogBound.MarkedWindows
