import SectionConjecture.LogBound.MarkedCatalogue.MergedBudgets
import SectionConjecture.LogBound.TorusLevels.PacketBlocks

/-!
# The depths of the packet blocks from the depths at each label

Item 5 of the map on #2098 and trchoice 165–206: `PacketBlocks.Depths` asks, at each key, for two
constants serving all labels and both H blocks, eventually in the raw index. Since the labels of
a packet are finite, constants chosen for each label separately can be replaced by their
maximum (`GateBlock.Ordinary.mono`, `GateBlock.Lead.mono`), and the finitely many eventual
statements hold together. So the constants stay independent of the raw index.

* `PacketBlocks.Depths.of_labels`: the depths of the packet from the depths at each label.
-/

set_option autoImplicit false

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

variable {g P hi V T} (b : g.PacketBlocks P hi V T)

/-- An upper bound for finitely many reals: the sum of their absolute values. -/
theorem le_sum_abs {ι : Type} [Fintype ι] (C : ι → ℝ) (a : ι) : C a ≤ ∑ a', |C a'| :=
  (le_abs_self _).trans
    (Finset.single_le_sum (f := fun a' => |C a'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a))

/-- **The depths of the packet from the depths at each label.** If at each key every label has
its own two constants, eventually in the raw index, for the ordinary depths of a common block,
and for the lead depths of the H block together with the ordinary depths of the internal H
block, then one pair of constants serves all labels at each key. -/
theorem Depths.of_labels [Fintype P.Label]
    (common : ∀ j (e : (g.packetCounts P hi V T).Key P j), e.test ≠ .H → ∀ a : P.Label,
      ∃ C₁ C₂ : ℝ, ∀ᶠ n in atTop, ∀ hn : (g.packetCounts P hi V T).start j ≤ n,
        (b.main n j hn e a).block.Ordinary (commonHeight w.w P) e.alt.1.exponent
          b.growth C₁ C₂ (orders hn e))
    (arc : ∀ j (e : (g.packetCounts P hi V T).Key P j) (he : e.test = .H) (a : P.Label),
      ∃ C₁ C₂ : ℝ, ∀ᶠ n in atTop, ∀ hn : (g.packetCounts P hi V T).start j ≤ n,
        (b.main n j hn e a).block.Lead r.window.toBand e.alt.1.val.val.1
          e.alt.1.exponent b.growth C₁ C₂ (orders hn e) ∧
        (b.internal n j hn e he a).block.Ordinary (commonHeight w.w P)
          e.alt.1.exponent b.growth C₁ C₂ (orders hn e)) :
    b.Depths := by
  constructor
  · intro j e he
    choose C₁ C₂ hC using common j e he
    refine ⟨∑ a, |C₁ a|, ∑ a, |C₂ a|, ?_⟩
    filter_upwards [Filter.eventually_all.mpr hC] with n hn h a
    exact (hn a h).mono (le_sum_abs C₁ a) (le_sum_abs C₂ a)
  · intro j e he
    choose C₁ C₂ hC using arc j e he
    refine ⟨∑ a, |C₁ a|, ∑ a, |C₂ a|, ?_⟩
    filter_upwards [Filter.eventually_all.mpr hC] with n hn h
    exact ⟨fun a => (hn a h).1.mono (le_sum_abs C₁ a) (le_sum_abs C₂ a),
      fun a => (hn a h).2.mono (le_sum_abs C₁ a) (le_sum_abs C₂ a)⟩

end PacketBlocks
end PricePlan
end
end SectionConjecture.LogBound.TorusLevels
