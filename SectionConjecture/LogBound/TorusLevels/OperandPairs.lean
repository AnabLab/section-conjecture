import SectionConjecture.LogBound.MarkedCatalogue.DirectedBlocks
import SectionConjecture.LogBound.TorusLevels.PacketBlocks

/-!
# Both orders on the whole mesh from one pair of operands

Proof-PrescribedRows §§4, 6–8. Put the marked operands at the
actual request, alternative and test, before choosing a direction
or a strike. The same unstruck pair and one rounding margin cover
the entire mesh. The lead and internal H blocks are ordered together.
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

/-- One raw marked pair at the calendar length of a request with
a margin `δ` in signal units for the shifts and fills. -/
abbrev PairAt (n j : ℕ) (ν : Request (2 * f.π.a) d) (y : g.Active)
    (k₀ : LogBound.Test) (δ : ℝ) :=
  GateBlock.AtPrice (P.two w.w) n j ((g.packetCounts P hi V T).len n j ν y)
    ((g.params i P).ordinary + (g.params i P).privateDim)
    (g.cutoff + δ / (units (P.two w.w) n j).R) g.env (T.rows n j ν y k₀)

/-- Unstruck operands of the geometric instructions. In particular,
the pair at H has a second version without the terminal actions. -/
structure OperandPairs where
  margin : ℕ → ℕ → ℝ
  positive : ∀ n j, 0 < margin n j
  main : ∀ n j, (g.packetCounts P hi V T).start j ≤ n →
    ∀ ν y k₀, P.Label → g.PairAt P hi V T n j ν y k₀ (margin n j)
  internal : ∀ n j, (g.packetCounts P hi V T).start j ≤ n →
    ∀ ν y, P.Label → g.PairAt P hi V T n j ν y .H (margin n j)
  growth : ℝ
  one : 1 ≤ growth
  logarithm : 5 * growth ≤ g.env.C * (1 + Real.log (r.round.k i)) ^ g.env.degree
  fee : 5 * (T.limit * (2 * z.lo / z.hi)) ≤ g.allowance * g.env.F

namespace OperandPairs

variable {g P hi V T} (b : g.OperandPairs P hi V T)
  {n j : ℕ} (hn : (g.packetCounts P hi V T).start j ≤ n)
  (e : (g.packetCounts P hi V T).Key P j)

/-- Install every ordered entry, using the same point gates over
the entire mesh. The shift is applied later by `GateBlock.marked`. -/
def packet : g.PacketBlocks P hi V T where
  main n j hn e a :=
    GateBlock.AtPrice.compile p (b.positive n j) (b.main n j hn e.ν e.alt e.test a) e.order
  internal n j hn e he a := by
    rcases e with ⟨ν, k₀, y, x, dir⟩
    change k₀ = .H at he
    subst k₀
    exact GateBlock.AtPrice.compile p (b.positive n j) (b.internal n j hn ν y a) dir
  growth := b.growth
  one := b.one
  logarithm := b.logarithm
  fee := b.fee

/-- The scores in the installed block are ready for any raw
strike on the grid, in both directions. -/
theorem main_scores {ω : ℝ} (hw : 0 < ω) (hi' : ∃ n : ℕ, ω = n) (a : P.Label)
    (l : Fin ((g.packetCounts P hi V T).len n j e.ν e.alt)) :
    ((b.packet.main n j hn e a).gates.rows l).OnGrid p ω :=
  GateBlock.AtPrice.on_grid p (b.positive n j) (b.main n j hn e.ν e.alt e.test a)
    e.order hw hi' l

theorem internal_scores (he : e.test = .H) {ω : ℝ} (hw : 0 < ω)
    (hi' : ∃ n : ℕ, ω = n) (a : P.Label)
    (l : Fin ((g.packetCounts P hi V T).len n j e.ν e.alt)) :
    ((b.packet.internal n j hn e he a).gates.rows l).OnGrid p ω := by
  rcases e with ⟨ν, k₀, y, x, dir⟩
  change k₀ = .H at he
  subst k₀
  exact GateBlock.AtPrice.on_grid p (b.positive n j) (b.internal n j hn ν y a)
    dir hw hi' l

/-- Dyadic cutoffs before choosing a mesh address. -/
def orders (hn : (g.packetCounts P hi V T).start j ≤ n) (y : g.Active) :
    Cutoffs (r.round.k i) (Flags.Amplitude.dyadic y.1.val.val.2.2) n j :=
  (g.modes P hi).cutoffs y.1 (packetCounts.ready hn).2.1 j

/-- Only one pair needs to be estimated across both orders and
the entire mesh. The common internal H pair pays ordinary depths. -/
structure Depths : Prop where
  common : ∀ j ν y k₀, k₀ ≠ LogBound.Test.H →
    ∃ C₁ C₂ : ℝ, ∀ᶠ n in atTop, ∀ hn : (g.packetCounts P hi V T).start j ≤ n,
      ∀ a, (b.main n j hn ν y k₀ a).block.Ordinary (commonHeight w.w P) y.1.exponent
        b.growth C₁ C₂ (orders hn y)
  arc : ∀ j ν y,
    ∃ C₁ C₂ : ℝ, ∀ᶠ n in atTop, ∀ hn : (g.packetCounts P hi V T).start j ≤ n,
      (∀ a, (b.main n j hn ν y .H a).block.Lead r.window.toBand y.1.val.val.1
        y.1.exponent b.growth C₁ C₂ (orders hn y)) ∧
      (∀ a, (b.internal n j hn ν y a).block.Ordinary (commonHeight w.w P)
        y.1.exponent b.growth C₁ C₂ (orders hn y))

theorem depths (h : b.Depths) : b.packet.Depths := by
  constructor
  · intro j e he
    obtain ⟨C₁, C₂, hc⟩ := h.common j e.ν e.alt e.test he
    refine ⟨C₁, C₂, ?_⟩
    filter_upwards [hc] with n hn
    intro ht a
    exact GateBlock.AtPrice.ordinary p (b.positive n j) _ e.order (hn ht a)
  · intro j e he
    obtain ⟨C₁, C₂, hc⟩ := h.arc j e.ν e.alt
    refine ⟨C₁, C₂, ?_⟩
    filter_upwards [hc] with n hn
    intro ht
    rcases e with ⟨ν, k₀, y, x, dir⟩
    change k₀ = .H at he
    subst k₀
    exact ⟨fun a => GateBlock.AtPrice.lead p (b.positive n j) _ dir ((hn ht).1 a),
      fun a => GateBlock.AtPrice.ordinary p (b.positive n j) _ dir ((hn ht).2 a)⟩

end OperandPairs
end PricePlan
end
end SectionConjecture.LogBound.TorusLevels
