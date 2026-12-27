import SectionConjecture.LogBound.TorusLevels.PacketDepths
import SectionConjecture.LogBound.TorusLevels.OperandPairs

/-!
# Uniform offsets before a mesh address is chosen

Proof-PrescribedRows §§6–8. Take the two constants over the whole
label set before choosing a direction or a strike.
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

namespace OperandPairs

variable {g P hi V T} (b : g.OperandPairs P hi V T)

/-- Uniformize offsets on the finite label set before compilation.
At H the main and internal bounds are made uniform together. -/
theorem Depths.of_labels [Fintype P.Label]
  (common : ∀ j ν y t, t ≠ LogBound.Test.H → ∀ a : P.Label,
    ∃ C₁ C₂ : ℝ, ∀ᶠ n in atTop, ∀ hn : (g.packetCounts P hi V T).start j ≤ n,
      (b.main n j hn ν y t a).block.Ordinary (commonHeight w.w P) y.1.exponent
        b.growth C₁ C₂ (orders hn y))
  (arc : ∀ j ν y (a : P.Label),
    ∃ C₁ C₂ : ℝ, ∀ᶠ n in atTop, ∀ hn : (g.packetCounts P hi V T).start j ≤ n,
      (b.main n j hn ν y .H a).block.Lead r.window.toBand y.1.val.val.1
        y.1.exponent b.growth C₁ C₂ (orders hn y) ∧
      (b.internal n j hn ν y a).block.Ordinary (commonHeight w.w P)
        y.1.exponent b.growth C₁ C₂ (orders hn y)) : b.Depths := by
  constructor
  · intro j ν y t ht
    choose C₁ C₂ hC using common j ν y t ht
    refine ⟨∑ a, |C₁ a|, ∑ a, |C₂ a|, ?_⟩
    filter_upwards [Filter.eventually_all.mpr hC] with n hn h a
    exact (hn a h).mono (PacketBlocks.le_sum_abs C₁ a) (PacketBlocks.le_sum_abs C₂ a)
  · intro j ν y
    choose C₁ C₂ hC using arc j ν y
    refine ⟨∑ a, |C₁ a|, ∑ a, |C₂ a|, ?_⟩
    filter_upwards [Filter.eventually_all.mpr hC] with n hn h
    exact ⟨fun a => (hn a h).1.mono (PacketBlocks.le_sum_abs C₁ a) (PacketBlocks.le_sum_abs C₂ a),
      fun a => (hn a h).2.mono (PacketBlocks.le_sum_abs C₁ a) (PacketBlocks.le_sum_abs C₂ a)⟩

end OperandPairs

end PricePlan

end
end SectionConjecture.LogBound.TorusLevels
