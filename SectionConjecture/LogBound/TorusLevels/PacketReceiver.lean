import SectionConjecture.LogBound.MarkedCatalogue.CloudLead
import SectionConjecture.LogBound.MarkedCatalogue.LocalGates
import SectionConjecture.LogBound.TorusLevels.PacketBlocks

/-!
# Local receiver inputs at the prescribed H address

Proof-InternalSpecialization §8. The two local contributions are
measured on the original block at the request embedding. Recover
that very block under the window numbering of the prescribed table.
The rate, normalization and receiver power come from the packet.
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

namespace PacketBlocks
attribute [local instance] Counts.finite

variable {g P hi V T} (b : g.PacketBlocks P hi V T)
  {n j : ℕ} (hn : (g.packetCounts P hi V T).start j ≤ n)
  (e : (g.packetCounts P hi V T).Key P j)

/-- No additional cutoff on the retained mode is needed for
the local Taylor estimate. -/
theorem amplitude :
    (2 : ℝ) ^ e.alt.1.val.val.2.2 ≤ (r.round.k i : ℝ) :=
  r.round.dyadic_le (P.two w.w) ((ProgramModes.depth e.alt.1).trans
    (r.round.after_start ((le_max_left _ _).trans hi)).2)

variable {C₀ δ : ℝ} {b₀ : TraceBounds f.π.a}
  (h : b.Covers Y b₀) (hp : (b.gates h).Prices)
  (ht : b₀.Ready w.w r E D B U.W t i C₀) (hc : C₀ ≤ g.env.C)

set_option maxHeartbeats 500000 in
/-- A single tail for all labels, addresses, replicas and embeddings
with the same fixed charges. The result uses the actual H entry of
the prescribed table, before choosing any receiver units. -/
theorem receiver (hr : g.env.Ready r.window.toBand (r.round.k i) δ) (F₁ F₂ : ℝ) :
    ∀ᶠ n in atTop, IsSquare (n + 1) → ∀ j (hn : (g.packetCounts P hi V T).start j ≤ n)
      (e : (g.packetCounts P hi V T).Key P j) (he : e.test = .H)
      (a : P.Label) (τ : qbar →+* ℂ_[p])
      (l : (b.main n j hn e a).block.LocalCosts r.window.toBand e.alt.1.exponent
        b.growth F₁ F₂ (orders hn e) ⟨p, Fact.out⟩ τ),
      let q := ((b.gates h).programs ht hc hp).rows.five n j hn e he
      let W := ((g.packetCounts P hi V T).price n j e.ν e.alt e.test : ℝ)
      let m := (b.arc hn e he).lead W a
      let copies := WindowCopies.common ((g.packetCounts P hi V T).positive n j hn e.ν) e.alt
      q.Ready g.env δ g.env.pivots (F₁ + F₂) ∧
      (g.params i P).weight q.u = (r.round.k i : ℝ) ^ q.α ∧
      q.lead a = m.pad copies ∧
      ∃ G : m.LeadGates r.window.toBand q.σ q.rate q.count
          ⟨p, Fact.out⟩ g.env.pivots (F₁ + F₂) τ,
        G.time = l.time ∧ G.errors = l.errors := by
  filter_upwards [MarkedRows.eventually_cheap ⟨p, Fact.out⟩ g.env.pivots (F₁ + F₂) (P.two w.w)]
    with n hn' hs j hn e he a τ l
  let y := (b.gates h).five ht hc n j hn e he
  let copies := WindowCopies.common ((g.packetCounts P hi V T).positive n j hn e.ν) e.alt
  change (y.entry.pad copies).Ready _ _ _ _ ∧
    (g.params i P).weight y.entry.u = (r.round.k i : ℝ) ^ y.entry.α ∧
    (y.entry.lead a).pad copies = _ ∧ _
  refine ⟨⟨hr, ?_, ?_, hn', hs⟩, ?_, ?_, ?_⟩
  · change r.window.admits y.entry.α y.entry.σ
    rw [y.alpha, y.sigma]
    exact (b.arc hn e he).admits
  · change Size _ y.entry.σ _ _ _ y.entry.count y.entry.Z y.entry.rate
    rw [y.sigma, y.count, y.normalization_eq, y.rate]
    exact b.lead_size hn e he
  · rw [y.mode, y.alpha]
    exact ((g.modes P hi).weight e.alt.1.val).1
  · exact congrArg (fun f => (f a).pad copies) y.lead
  · let W := ((g.packetCounts P hi V T).price n j e.ν e.alt e.test : ℝ)
    let m := (b.arc hn e he).lead W a
    change ∃ G : m.LeadGates _ y.entry.σ y.entry.rate y.entry.count _ _ _ _,
      G.time = l.time ∧ G.errors = l.errors
    rw [y.sigma, y.rate, y.count]
    exact ⟨l.lead (A := g.allowance) (W := W) (b.main n j hn e a).size
      (g.strike_bound P e.strike) (b.arc hn e he).admits (b.lead_orders hn e he)
      (amplitude e), rfl, rfl⟩

end PacketBlocks
end PricePlan
end
end SectionConjecture.LogBound.TorusLevels
