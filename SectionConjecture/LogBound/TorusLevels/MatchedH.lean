import SectionConjecture.LogBound.LocalSplitting.FixedRoots
import SectionConjecture.LogBound.TorusLevels.WitnessPacket
import SectionConjecture.LogBound.TorusLevels.RootReadings

/-!
# A common live witness for the two signs at H

Trchoice 407–425. Match the pointwise negative evaluations with the
same root witness as the positive reading, uniformly over all strikes.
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
/-- The H part of the signed receiver on a single successful cell, trchoice 407–425.
The live witness fixes the roots before either direction or strike is evaluated.
The unpadded common index is sent forward only on the negative observation. -/
theorem root_readings_H [HasFullValueGroup]
    (hr : g.env.Ready r.window.toBand (r.round.k i) δ) (F₁ F₂ : ℝ) {pool : Fountain p}
    {N j j₀ c₀ : ℕ} {η : ℝ} {a : RowAssembly.Cloud w.w P d params₀ Y N}
    {sel : ℕ → ℕ}
    {O : ((augmented a ((book₀).rows.series pool)).batch.stage.T.retain sel).experiment.Outcome}
    {s₀ : (book₀).rows.Strikes j η}
    {hr' : (book₀).rows.LossReads pool a}
    {hsel : StrictMono sel} {hok : ∀ᶠ l in O.cloud, O.ok j l j₀}
    {hsq : ∀ᶠ l in O.cloud, IsSquare (sel (O.index l) + 1)}
    {hfit : ∀ᶠ n in atTop, IsSquare (n + 1) → ∀ hn : (book₀).rows.start j ≤ n,
      ∀ z, Success a ((book₀).rows.series pool) j (n := n) z → s₀.Fits hr' c₀ n hn}
    (e : (s₀.menu hr' hsel hok hsq hfit).Cell) (ν : Request (2 * f.π.a) d)
    {L₀ : Request (2 * f.π.a) d → g.Active → ℕ}
    (hpos : ∀ μ y, 0 < L₀ μ y)
    (hL : ∀ᶠ l in O.cloud, (book₀).len (sel (O.index l)) j = L₀)
    {widths : ℕ → Request (2 * f.π.a) d → ℕ} (hwid : ∀ l μ, 0 < widths l μ)
    (covers : ∀ j₀ l, O.ok j l j₀ → ∀ μ, LogBound.Test → g.Active →
      Hubs.RootCover p ((params₀).ordinary + (params₀).privateDim) (widths l μ))
    (w₀ : ∀ l μ, UnitGrid.Torus p (widths l μ))
    (Live : ∀ j n, (book₀).start j ≤ n → ∀ (_ : Request (2 * f.π.a) d) (_ : g.Active) z,
      Success a ((book₀).rows.series pool) j (n := n) z → Prop)
    (witness : ∀ j n hn μ y z hz, Live j n hn μ y z hz →
      LocalSplitting.SuccessWitness p ((book₀).len n j μ y))
    (φ : (book₀).Matching pool a)
    (hφ : (successListsOf (a := book₀) Live witness).Realizes φ)
    (values : Bool → ℝ → ℕ → Volume.Terms (L₀ ν (s₀.alt ν .H)))
    (read :
      let R := ((matchedCell e ((book₀).padded φ)).pair ν .H).Rp
      ∀ᶠ l in O.cloud, ∀ (hl : l ∈ e.S) (hfix : (book₀).len (sel (O.index l)) j = L₀),
        let n := sel (O.index l)
        let hn : (book₀).start j ≤ n := (e.live hl).2.choose
        let z := sample (augmented a ((book₀).rows.series pool)).batch.stage.setup sel O l j₀
        let ho := (s₀.menu hr' hsel hok hsq hfit).ok l (e.live hl)
        let hz := success ho
        let y := s₀.alt ν .H
        let len := congrFun (congrFun hfix ν) y
        let cover := covers j₀ l ho ν .H y
        ∃ live : Live j n hn ν y z hz,
          let wit := witness j n hn ν y z hz live
          wit.R.σ = z.1.1.2.2.2 ν ∧
          ∀ (dir : Bool) (t : (s₀.mesh ν .H).mesh.Q),
            let actual := values dir (R * t) l
            let k := s₀.presc ν .H dir t
            (∀ v : Fin ((book₀).len n j ν y),
              actual.minus (Fin.cast len (wit.lists.forward v)) =
                ((book₀).hubAt pool hn k z false v).limit (cover.lower (w₀ l ν))) ∧
            let q := (book₀).rows.five n j hn k rfl
            let W := ((count₀).price n j k.ν k.alt k.test : ℝ)
            let m := (b.arc hn k rfl).lead W z.1.1.2.1
            ∃ lc : (b.main n j hn k z.1.1.2.1).block.LocalCosts r.window.toBand k.alt.1.exponent
                b.growth F₁ F₂ (orders hn k) ⟨p, Fact.out⟩ (z.1.1.2.2.2 ν),
            ∀ (hw : (params₀).weight q.u = (r.round.k i : ℝ) ^ q.α)
              (G : m.LeadGates r.window.toBand q.σ q.rate q.count ⟨p, Fact.out⟩ g.env.pivots
                (F₁ + F₂) (z.1.1.2.2.2 ν)),
              G.time = lc.time → G.errors = lc.errors →
              q.WitnessWindows (z := z) ν (((count₀).three j).trans hn) pool m wit.R hw G
                cover (w₀ l ν) (fun c => actual.plus (Fin.cast len c))) :
  RootReadings (a := book₀) (s₀ := s₀) (j := j) (L₀ := L₀)
    φ e hpos hL ν .H hwid covers w₀ values := by
  let R := ((matchedCell e ((book₀).padded φ)).pair ν .H).Rp
  let actual := fun dir (t : (s₀.mesh ν .H).mesh.Q) => values dir (R * t)
  let cover := fun l (hl : l ∈ e.S) =>
    covers j₀ l ((s₀.menu hr' hsel hok hsq hfit).ok l (e.live hl)) ν .H (s₀.alt ν .H)
  refine ⟨fun _ => ?_, fun ne => (ne rfl).elim, ?_⟩
  · apply positive_at_witness b h hp ht hc hr F₁ F₂ e ν hpos hL
      (internalLists O widths hwid covers) w₀ cover actual
    filter_upwards [read] with l hread hl hfix
    obtain ⟨live, hσ, hboth⟩ := hread hl hfix
    exact ⟨_, hσ, fun dir t => (hboth dir t).2⟩
  intro dir t v
  filter_upwards [read] with l hread hl hfix ho
  obtain ⟨live, -, hboth⟩ := hread hl hfix
  have horder := (alignedTrial_of_lists (successListsOf (a := book₀) Live witness)
    hφ e ν hl hfix live).1
  change (actual dir t l).minus (physicalOrder φ e (L₀ := L₀) ν .H l v) = _
  have act {m n : ℕ} (e : m = n) (π : Equiv.Perm (Fin m)) (i : Fin n) :
      (e ▸ π : Equiv.Perm (Fin n)) i = Fin.cast e (π (Fin.cast e.symm i)) := by
    subst n
    rfl
  rw [horder, act]
  exact (hboth dir t).1 (Fin.cast (congrFun (congrFun hfix ν) (s₀.alt ν .H)).symm v)

end PacketBlocks
end PricePlan
end
end SectionConjecture.LogBound.TorusLevels
