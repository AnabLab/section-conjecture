import SectionConjecture.LogBound.PriceChange.BeltNegative
import SectionConjecture.LogBound.PriceChange.ValuedGrid
import SectionConjecture.LogBound.TorusLevels.BeltWitness
import SectionConjecture.LogBound.TorusLevels.TwoSigns
import SectionConjecture.LogBound.TorusLevels.HubAtH
import SectionConjecture.LogBound.TorusLevels.PacketScores
import SectionConjecture.LogBound.TorusLevels.PacketSpecialization
import SectionConjecture.LogBound.TorusLevels.MatchedGates

/-!
# The two readings of one H key

Apply the common score and the unpadded hub identity at the receiver's forward
order. The same tuple and the same coefficients are used for both signs.
The two slot readings and the identification of the axes are hypotheses.
-/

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
  {prep₀ : c.Prepared o.I.u} {f : prep₀.Fixed} {C₁ : ℕ} {r : Stages f C₁}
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

variable [Algebra f.π.F ℂ]
attribute [local instance] Model.space Model.prob Model.aux Model.markov
open RowLaws PadicSchanuel.LocalWeights VolumeComparison.PriceSelection
attribute [local instance] Observation.space JointPlan.Source.finite
open RowAssembly PriceBounds CostedLists MarkedSelection
open RowExtension ThermalSamples MarkedCatalogue CatalogueLevels
variable {d : ℕ} {Y : Roof qbar Set.univ}
open RowAssembly.Lists
namespace PricePlan

variable {U : Opens D} {w : Working U} (g : PricePlan r E B t w)
  (P : Packet r E D B U.W t i w.w.q)

open Construction ProgramModes

variable (hi : g.threshold ≤ i) {z : Regime}
  (V : Calendars r.window.toBand g.depth (r.round.k i) z)
  (T : ProgramTerms (2 * f.π.a) d g.Active)

open SignedSamples
attribute [local instance] GateBlock.fintype GateBlock.field GateBlock.number

attribute [local instance] Suite.field Suite.number Suite.finite Suite.rows Suite.cols
  Suite.inhabited MarkedRows.field MarkedRows.number MarkedRows.fintype Parameters.finite

namespace OperandPairs

variable {g P hi V T} (b : g.OperandPairs P hi V T)
  {C₀ : ℝ} {b₀ : TraceBounds f.π.a}
  (h : b.packet.Covers Y b₀) (hp : (b.packet.gates h).Prices)
  (ht : b₀.Ready w.w r E D B U.W t i C₀) (hc : C₀ ≤ g.env.C)
  {n j : ℕ} (hn : (g.packetCounts P hi V T).start j ≤ n)
  (e : (g.packetCounts P hi V T).Key P j) (he : e.test = .H)

open VolumeComparison.Puiseux FullRows Flags RecoveredTables
open OAI.AlgebraicGeometry.ZilberPink Nonstandard Grid
open Flags DigitBlocks MarkedWires ShortTranslations ScalarCopy
open PolyAction PolynomialFrames PadicSchanuel
open TorusCovariance OrderedBounds EndpointFlags RegisterMatch
open MarkedWindows
open scoped Classical
attribute [local instance] Counts.finite WindowPrograms.finite

local notation "book₁" => Counts.Gates.programs (PacketBlocks.gates (OperandPairs.packet b) h) ht hc hp
local notation "count₁" => PricePlan.packetCounts g P hi V T
local notation "params₁" => PricePlan.params g i P
local notation "len₁" => Counts.len count₁ n j (Presc.ν e) (Presc.alt e)
local notation "q₁" => Prescribed.five (WindowPrograms.rows book₁) n j hn e he
local notation "weight₁" => (Counts.price count₁ n j (Presc.ν e) (Presc.alt e) (Presc.test e) : ℝ)
local notation "hb₁" => Nat.le_trans (Counts.three count₁ j) hn

variable [HasFullValueGroup] (pool : Fountain p) (hs : IsSquare (n + 1))
  (obs : (PricePlan.params g i P).Point p P.Label (Request (2 * f.π.a) d) n)
  (wit : LocalSplitting.SuccessWitness p
    (Counts.len (PricePlan.packetCounts g P hi V T) n j (Presc.ν e) (Presc.alt e)))
  {N : ℕ} (cover : Hubs.RootCover p
    ((PricePlan.params g i P).ordinary + (PricePlan.params g i P).privateDim) N)
  (u : UnitGrid.Torus p N)

local notation "charge₁" =>
  VolumeComparison.Level.R (PriceRows.units (P.two w.w) n j) * (Presc.strike e : ℝ)
local notation "label₁" => Prod.fst (Prod.snd (Prod.fst (Prod.fst obs)))
local notation "sigma₁" => Prod.snd (Prod.snd (Prod.snd (Prod.fst (Prod.fst obs)))) (Presc.ν e)
local notation "arc₁" => ArcGates.lead (PacketBlocks.arc (OperandPairs.packet b) hn e he) weight₁ label₁
local notation "comm₁" => ArcGates.internal (PacketBlocks.arc (OperandPairs.packet b) hn e he) weight₁ label₁
local notation "copies₁" => WindowCopies.common (Counts.positive count₁ n j hn (Presc.ν e)) (Presc.alt e)

local notation "copied₁" => FiveData.internal q₁ label₁

set_option maxHeartbeats 400000 in
/-- Use the level of the actual issued five-term entry for the unpadded hub. -/
theorem hubAt_five_level (v : Fin (len₁)) :
    letI : Nonempty (((comm₁).suite false).Q v) := ⟨Sum.inl none⟩
    (book₁).hubAt pool hn e obs false v =
      (((comm₁).receiver (params₁) pool (hb₁) ⟨(q₁).u, (q₁).one⟩ false)).row v (comm₁).slot ((P.atReceiver w.w d (params₁) obs e.ν)) := by
  let _ : Nonempty (((comm₁).suite false).Q v) := ⟨Sum.inl none⟩
  have mode : (⟨(g.modes P hi).level e.alt.1, ((g.modes P hi).weight e.alt.1.val).2.1⟩ :
      {a : (params₁).Λ // 1 ≤ (params₁).weight a}) = ⟨(q₁).u, (q₁).one⟩ :=
    Subtype.ext ((b.packet.gates h).five ht hc n j hn e he).mode.symm
  exact (b.packet.hubAt_H h hp ht hc pool hn e he obs v).trans
    (congrArg (fun a : {a : (params₁).Λ // 1 ≤ (params₁).weight a} =>
      ((comm₁).receiver (params₁) pool (hb₁) a false).row v (comm₁).slot ((P.atReceiver w.w d (params₁) obs e.ν))) mode)

include hs in
set_option maxHeartbeats 400000 in
/-- Exact common scores at the installed level and the observed label. -/
theorem common_scored_at_H (v : Fin (len₁)) :
    (((comm₁).rows v).mark false (charge₁)).test.Scored (.frost .full) (((params₁).charge n (q₁).u)) 0
      (pool.deluge.ι ∘ (((comm₁).receiver (params₁) pool (hb₁) ⟨(q₁).u, (q₁).one⟩ false)).w v) := by
  have mode : (q₁).u = (g.modes P hi).level e.alt.1 :=
    ((b.packet.gates h).five ht hc n j hn e he).mode
  have hv := ((g.modes P hi).weight e.alt.1.val).2
  refine (comm₁).scored (c := params₁) (pool := pool) (l := (q₁).u) (q := e.strike)
    false hs ?_ ?_ v
  · rw [mode]
    exact g.strike P hi e.alt.1 j e.strike.property
  · rw [mode]
    exact b.internal_scores hn e he (zero_lt_one.trans_le hv.1) hv.2 (label₁)

open OAI.AlgebraicGeometry.ZilberPink Nonstandard Grid
open Flags DigitBlocks MarkedWires ShortTranslations ScalarCopy
open PolyAction PolynomialFrames PadicSchanuel
open TorusCovariance OrderedBounds EndpointFlags RegisterMatch
open MarkedWindows

variable [OperatorBounds] {κ : Region} {Z : Systems} {S : Polylogarithm.Shape}
    {I : Type} [Fintype I] [DecidableEq I] {d₀ : ℕ}
    {B₀ : RegisterMatch.Layout Z S I d₀} {ι : S.Q} {C₂ : B₀.shape.Code}
    {β : ChargeScale ℕ}
    {side : ℕ → OAI.NumberTheory.Transcendence.Schanuel.Presentation.Side}
    {price₀ : ∀ l, NonarchimedeanPrice ℂ (β.t l)}
    {X : Type} [PseudoMetricSpace X] {P₁ : ℕ} [NeZero P₁]
    {n₁ n₂ m₀ d₁ h₁ : ℕ}
    (D₁ : OperandLetters.Design)
    (rows : Fin m₀ → MarkedWindows.Row B₀ κ C₂ ι h₁ d₁ P₁ (β.envₚ side price₀) X)
    (program : ∀ a, (rows a).Program (D₁.pair.term (PriceRows.units (P.two w.w) n j).R false) (D₁.pair.term (PriceRows.units (P.two w.w) n j).R true))
    (order : Fin n₁ ≃ Fin m₀ × Fin P₁) (perm : Equiv.Perm (Fin n₁))
    (cal : ∀ a, (rows a).Calculation) (length : n₂ = n₁)
    (size : Counts.len (PricePlan.packetCounts g P hi V T) n j (Presc.ν e) (Presc.alt e) = n₂)
    (l₁ : ℕ) {δ F₁ F₂ : ℝ}

local notation "reading₁" =>
  receiverObservation rows order perm LogBound.Test.H
    (fun a => MarkedWindows.Row.Program.onGrid
      (MarkedWindows.Row.Program.untransfer (program a)) p (OperandPairs.margin b n j))
    cal length (Presc.order e) (charge₁) l₁

set_option maxHeartbeats 400000 in
/-- The two conclusions for one physical observation expected by `root_readings_H`. -/
def KeyRead (F₁ F₂ : ℝ) (reading : Volume.Terms n₂) : Prop :=
    (∀ v, reading.minus (Fin.cast size (wit.lists.forward v)) =
      ((book₁).hubAt pool hn e obs false v).limit (cover.lower u)) ∧
    ∃ cost : ((b.packet.main n j hn e (label₁)).block.LocalCosts
      r.window.toBand e.alt.1.exponent b.packet.growth F₁ F₂ (PacketBlocks.orders hn e) ⟨p, Fact.out⟩ (sigma₁)), ∀ (hw : ((params₁).weight (q₁).u = (r.round.k i : ℝ) ^ (q₁).α)) (G₀ : ((arc₁).LeadGates r.window.toBand (q₁).σ (q₁).rate (q₁).count ⟨p, Fact.out⟩
          g.env.pivots (F₁ + F₂) (sigma₁))),
      G₀.time = cost.time → G₀.errors = cost.errors →
      (q₁).WitnessWindows (z := obs) e.ν (hb₁) pool (arc₁) wit.R hw G₀ cover u
        (fun c => reading.plus (Fin.cast size c))

set_option maxHeartbeats 400000 in
/-- Both charged readings at a physical slot and the given embedding. -/
def KeySlots (tup : (arc₁).L → ℂ_[p]) (σ₀ : qbar →+* ℂ_[p]) : Prop :=
    ∀ v : Fin (len₁),
      let c := wit.lists.forward v
      letI : Nonempty (((comm₁).suite false).Q v) := ⟨Sum.inl none⟩
      (((comm₁).rows v).mark false (charge₁)).test.Scored (.frost .full) (((params₁).charge n (q₁).u)) 0
        (pool.deluge.ι ∘ (((comm₁).receiver (params₁) pool (hb₁) ⟨(q₁).u, (q₁).one⟩ false)).w v) →
      (let row := ((arc₁).rows c).mark true (charge₁)
       ∀ a, AbsoluteM (σ₀.comp (arc₁).ι) tup (row.gate a).val ∧
         AbsoluteM (σ₀.comp (arc₁).ι) tup (row.gate a).inv) →
      (reading₁).minus (Fin.cast size c) =
        ((((comm₁).receiver (params₁) pool (hb₁) ⟨(q₁).u, (q₁).one⟩ false)).row v (comm₁).slot ((P.atReceiver w.w d (params₁) obs e.ν))).limit (cover.lower u) ∧
      PlusSlot D₁ (PriceRows.units (P.two w.w) n j).R_pos p (b.margin n j)
        rows program order perm .H cal length (Fin.cast size c) e.order l₁
        pool.deluge.lift (σ₀.comp (arc₁).ι) tup
        (PriceRows.price (params₁) n (q₁).u ((P.atReceiver w.w d (params₁) obs e.ν))).2 ((arc₁).rows c)

include hs in
set_option maxHeartbeats 400000 in
/-- The pointwise obligation in root_readings_H at either direction of a
prescribed H key. The receiver hypothesis is PacketBlocks.receiver on this
day with these costs. The slot input uses the unpadded internal row, the
same physical arc position, and the original decoded charge for both signs. -/
theorem at_one_H_key
    (hσ : wit.R.σ = (sigma₁))
    (lc : ((b.packet.main n j hn e (label₁)).block.LocalCosts
      r.window.toBand e.alt.1.exponent b.packet.growth F₁ F₂ (PacketBlocks.orders hn e) ⟨p, Fact.out⟩ (sigma₁)))
    (receiver : (q₁).Ready g.env δ g.env.pivots (F₁ + F₂) ∧ (((params₁).weight (q₁).u = (r.round.k i : ℝ) ^ (q₁).α)) ∧
      (q₁).lead (label₁) = (arc₁).pad (copies₁) ∧
      ∃ G₀ : ((arc₁).LeadGates r.window.toBand (q₁).σ (q₁).rate (q₁).count ⟨p, Fact.out⟩ g.env.pivots (F₁ + F₂) (sigma₁)), G₀.time = lc.time ∧ G₀.errors = lc.errors)
    (tup : (arc₁).L → ℂ_[p])
    (axes : ∀ G₀ : ((arc₁).LeadGates r.window.toBand (q₁).σ (q₁).rate (q₁).count ⟨p, Fact.out⟩ g.env.pivots (F₁ + F₂) (sigma₁)), G₀.time = lc.time → G₀.errors = lc.errors →
      ∃ (ψ : wit.R.A ↪ (arc₁).L) (axis : G₀.Shared → ((q₁).internal (label₁)).L) (ε C' : ℝ),
        (q₁).WitnessAxes e.ν (arc₁) wit.R G₀ ψ axis ε C' ∧
        (∀ a, tup (ψ a) = wit.R.a a) ∧
        ∀ l : G₀.Shared, tup l =
          (((q₁).five d pool e.ν (hb₁)).internal.receiver (label₁)).x (axis l) *
          ReceiverRows.restrict ((q₁).internal (label₁)).slot (cover.lower u) (axis l) ^
            ((((q₁).five d pool e.ν (hb₁)).internal.receiver (label₁)).wind (axis l) : ℕ))
    (slots : b.KeySlots h hp ht hc hn e he pool obs wit cover u D₁ rows program order perm
      cal length size l₁ tup wit.R.σ) :
    b.KeyRead h hp ht hc hn e he pool obs wit cover u size F₁ F₂ (reading₁) := by
  obtain ⟨ready, hw₀, written, G₀, ht₀, he₀⟩ := receiver
  have two (hw : ((params₁).weight (q₁).u = (r.round.k i : ℝ) ^ (q₁).α))
      (G₁ : ((arc₁).LeadGates r.window.toBand (q₁).σ (q₁).rate (q₁).count ⟨p, Fact.out⟩ g.env.pivots (F₁ + F₂) (sigma₁))) (ht₁ : G₁.time = lc.time)
      (he₁ : G₁.errors = lc.errors) :
      (∀ v, (reading₁).minus (Fin.cast size (wit.lists.forward v)) =
        ((book₁).hubAt pool hn e obs false v).limit (cover.lower u)) ∧
      (q₁).WitnessWindows (z := obs) e.ν (hb₁) pool (arc₁) wit.R hw G₁ cover u
        (fun c => (reading₁).plus (Fin.cast size c)) := by
    obtain ⟨ψ, axis, ε, C', ax, assigned, lower⟩ := axes G₁ ht₁ he₁
    refine FiveData.WitnessAxes.two_signs (z := obs) (hw := hw) (cover := cover) (u := u) D₁ (PriceRows.units (P.two w.w) n j).R_pos
      (b.margin n j) rows program order perm cal length size e.order l₁ wit ax
      ready hσ (copies₁) written tup assigned lower
      (fun v => (book₁).hubAt pool hn e obs false v) ?_
      (b.lead_scored h hp ht hc hn e (label₁) pool hs he)
    intro v c conv
    have read := slots v (b.common_scored_at_H h hp ht hc hn e he pool hs obs v) conv
    have hub := b.hubAt_five_level h hp ht hc hn e he pool obs v
    refine ⟨read.1.trans (congrArg (fun a => Hubs.Row.limit a (cover.lower u)) hub.symm), ?_⟩
    have changeCharge (s : ℝ) (hh : (params₁).charge n (q₁).u = s) :
        PlusSlot D₁ (PriceRows.units (P.two w.w) n j).R_pos p (b.margin n j)
          rows program order perm .H cal length (Fin.cast size c) e.order l₁
          pool.deluge.lift (wit.R.σ.comp (arc₁).ι) tup
          (RowLaws.Parameters.atCharge
            (PriceRows.price (params₁) n (q₁).u (P.atReceiver w.w d (params₁) obs e.ν)).2 hh)
          ((arc₁).rows c) := by
      subst s
      exact read.2
    exact changeCharge _ (congrArg (· * VolumeComparison.tick n) hw)
  exact ⟨(two hw₀ G₀ ht₀ he₀).1, lc, fun hw G₁ ht₁ he₁ => (two hw G₁ ht₁ he₁).2⟩

end OperandPairs
end PricePlan
end
end SectionConjecture.LogBound.TorusLevels
