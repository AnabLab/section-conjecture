import SectionConjecture.LogBound.TorusLevels.WitnessPacket
import SectionConjecture.LogBound.TorusLevels.RootReadings

/-! The internal unpadded row on the common bank at H. -/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusLevels

noncomputable section

open SAV Filter Topology OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Vertical Division Complexity Equations JetHeight
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection.Geometry
attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k]
  [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {B : Disk l.T ℂ_[p]} {W : Set (D.S → ℂ_[p])} {t i : ℕ}

open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open MarkedDraws
attribute [local instance] Packet.ground Packet.tower

open MarkedCentres PriceRows Scales TorusCharts
attribute [local instance] Minors.field Minors.number Minors.finite
open MeasureTheory VolumeComparison ReceiverCost
open scoped EmbeddingLaw
open Marking Vertical AGp.Mark JointPlan PeriodBoxes Sampling
attribute [local instance] Packet.positive probability

variable [NumberField f.π.F] [Algebra f.π.F ℂ]
attribute [local instance] Model.space Model.prob Model.aux Model.markov
open RowLaws PadicSchanuel.LocalWeights VolumeComparison.PriceSelection
attribute [local instance] Observation.space JointPlan.Source.finite
open RowAssembly PriceBounds CostedLists MarkedSelection
open RowExtension ThermalSamples MarkedCatalogue CatalogueLevels
local instance matchedHSpaceLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds
variable {d : ℕ} {Y : Roof qbar Set.univ}
open RowAssembly.Lists
namespace PricePlan

variable {U : Opens D} {w : Working U} (g : PricePlan r E B t w)
  (P : Packet r E D B U.W t i w.w.q)

open Construction ProgramModes

variable (hi : g.threshold ≤ i) {z : Regime}
  (V : Calendars r.window.toBand g.depth (r.round.k i) z)
  (T : ProgramTerms (2 * f.π.a) d g.Active)

open SignedSamples VolumeComparison.Puiseux FullRows
open Scales RowExtension RecoveredTables
open scoped Classical
attribute [local instance] GateBlock.fintype GateBlock.field GateBlock.number
  MarkedRows.field MarkedRows.number MarkedRows.fintype

namespace PacketBlocks
attribute [local instance] Counts.finite WindowPrograms.finite

variable {g P hi V T} (b : g.PacketBlocks P hi V T)
  {C₀ δ : ℝ} {b₀ : TraceBounds f.π.a}
  (h : b.Covers Y b₀) (hp : (b.gates h).Prices)
  (ht : b₀.Ready w.w r E D B U.W t i C₀) (hc : C₀ ≤ g.env.C)

local notation "book₀" => Counts.Gates.programs (PacketBlocks.gates b h) ht hc hp
local notation "count₀" => PricePlan.packetCounts g P hi V T
local notation "params₀" => PricePlan.params g i P

open Volume Flags WindowPrograms Prescribed.Strikes

set_option maxHeartbeats 400000 in
omit [NumberField f.π.F] in
/-- The unpadded internal H hub uses the packet's second gate and original mode. -/
theorem hubAt_H [HasFullValueGroup] (pool : Fountain p) {n j : ℕ}
    (hn : (count₀).start j ≤ n) (key : (count₀).Key P j) (he : key.test = .H)
    (z₁ : (params₀).Point p P.Label (Request (2 * f.π.a) d) n)
    (v : Fin ((count₀).len n j key.ν key.alt)) :
    let W := ((count₀).price n j key.ν key.alt key.test : ℝ)
    let C := (b.internal n j hn key he z₁.1.1.2.1).gates.marked g.allowance W
      (g.strike_bound P key.strike)
    let F := C.receiver (params₀) pool (((count₀).three j).trans hn)
      ⟨(g.modes P hi).level key.alt.1, ((g.modes P hi).weight key.alt.1.val).2.1⟩ false
    letI : Nonempty ((C.suite false).Q v) := ⟨Sum.inl none⟩
    (book₀).hubAt pool hn key z₁ false v =
      F.row v C.slot (P.atReceiver w.w d (params₀) z₁ key.ν) := by
  let installed := (b.gates h).five ht hc n j hn key he
  have rows : (book₀).internalRows hn key z₁.1.1.2.1 = installed.entry.internal z₁.1.1.2.1 :=
    dite_eq_left he
  have mode : (book₀).internalLevel hn key =
      ⟨(g.modes P hi).level key.alt.1, ((g.modes P hi).weight key.alt.1.val).2.1⟩ := by
    apply Subtype.ext
    unfold WindowPrograms.internalLevel
    rw [dite_eq_left he]
    exact installed.mode
  unfold WindowPrograms.hubAt
  rw [mode]
  exact congrArg (fun C : MarkedRows (P.two w.w) n j ((count₀).len n j key.ν key.alt)
      ((units (P.two w.w) n j).R * key.strike) ((params₀).ordinary + (params₀).privateDim) =>
    let F := C.receiver (params₀) pool (((count₀).three j).trans hn)
      ⟨(g.modes P hi).level key.alt.1, ((g.modes P hi).weight key.alt.1.val).2.1⟩ false
    letI : Nonempty ((C.suite false).Q v) := ⟨Sum.inl none⟩
    F.row v C.slot (P.atReceiver w.w d (params₀) z₁ key.ν))
      (rows.trans (congrFun installed.internal z₁.1.1.2.1))

end PacketBlocks
end PricePlan
end
end SectionConjecture.LogBound.TorusLevels
