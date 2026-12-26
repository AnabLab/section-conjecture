import SectionConjecture.LogBound.OperandCosts.Charges
import SectionConjecture.LogBound.OperandCosts.Estimates

/-!
# Per-label estimates for the prescribed operands

Trmean 190–222 and trchoice 34–107. For H, the point and seed offsets in the internal
reading can have different bounds from the lead reading. Synchronize those constants
and the two tails before applying the existing estimate at each label.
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
  (T : OperandLetters.Instructions (2 * f.π.a) d g.Active)

open SignedSamples OperandSheets OperandCosts
attribute [local instance] GateBlock.fintype GateBlock.field GateBlock.number

namespace Placements

variable {g P hi V T} (A : g.Placements P hi V T) (cost : Prices g i z T.limit)

attribute [local instance] Banks.finite Banks.field Banks.number

/-- Assemble the three comparisons at their actual calendar orders. The main and internal
estimates for H can have independent offset constants and starting indices. The internal
comparison needs only the point and seed costs. -/
theorem estimates_of_charges
    (ordinaryCosts : ∀ j ν y t, t ≠ LogBound.Test.H → ∀ a : P.Label,
      ∃ U V' : ℝ, ∀ᶠ n in atTop, ∀ hn : (g.issuedCounts P hi V T).start j ≤ n,
        ∃ q : Charges (A.main n j hn ν y t a) g.env.F (commonHeight w.w P)
          cost.growth U V' (OperandPairs.orders hn y),
          ∀ l, q.Pays l (commonHeight w.w P) (r.round.k i ^ y.1.exponent))
    (leadCosts : ∀ j ν y (a : P.Label),
      ∃ U V' : ℝ, ∀ᶠ n in atTop, ∀ hn : (g.issuedCounts P hi V T).start j ≤ n,
        ∃ (q : Charges (A.main n j hn ν y .H a) g.env.F
            (ordinary r.window.toBand (r.round.k i)) cost.growth U V' (OperandPairs.orders hn y))
          (time : Set (A.main n j hn ν y .H a).L),
          (∀ l ∉ time, q.Pays l
            (ordinary r.window.toBand (r.round.k i) + ramp r.window.toBand (r.round.k i))
            (r.round.k i ^ y.1.exponent)) ∧
          (∀ l ∈ time, q.Pays l 1 (r.round.k i ^ (y.1.val.val.1 : ℝ))))
    (internalCosts : ∀ j ν y (a : P.Label),
      ∃ U V' : ℝ, ∀ᶠ n in atTop, ∀ hn : (g.issuedCounts P hi V T).start j ≤ n,
        let L := (A.inside n j hn ν y a).banks
        ∃ point seed : VolumeComparison.Puiseux.GrowthBudget L.K L.e,
          (Fintype.card L.L : ℝ) ≤ g.env.F ∧ L.s = point.merge seed ∧
          point.offset ≤ U ∧ seed.offset ≤ V' ∧
          ∀ l, AxisCharge cost.growth (commonHeight w.w P) (r.round.k i ^ y.1.exponent)
            (point.slope l) (L.S l) ∧
            AxisCharge cost.growth (commonHeight w.w P) (r.round.k i ^ y.1.exponent)
              (seed.slope l) (L.S l)) :
    A.Estimates cost := by
  have hk := P.two w.w
  have hg := zero_lt_one.trans_le cost.one
  have hH := zero_lt_one.trans_le (one_le_commonHeight w.w P)
  constructor
  · intro j ν y t ht a
    obtain ⟨U, V', h⟩ := ordinaryCosts j ν y t ht a
    refine ⟨U, V', ?_⟩
    filter_upwards [h] with n hn hstart
    obtain ⟨q, hq⟩ := hn hstart
    exact q.common hk hg hH hq
  · intro j ν y a
    obtain ⟨U, V', h⟩ := leadCosts j ν y a
    obtain ⟨U₀, V₀, h₀⟩ := internalCosts j ν y a
    refine ⟨max U U₀, max V' V₀, ?_⟩
    filter_upwards [h, h₀] with n hn hn₀ hstart
    obtain ⟨q, time, hu, ht⟩ := hn hstart
    obtain ⟨point, seed, count, budget, hp, hs, haxes⟩ := hn₀ hstart
    refine ⟨?_, Charges.internal_common point seed count budget
      (hp.trans (le_max_right _ _)) (hs.trans (le_max_right _ _)) hk hg hH haxes⟩
    let q' : Charges (A.main n j hstart ν y .H a) g.env.F
        (ordinary r.window.toBand (r.round.k i)) cost.growth (max U U₀) (max V' V₀)
        (OperandPairs.orders hstart y) :=
      { q with first := q.first.trans (le_max_left _ _)
               second := q.second.trans (le_max_left _ _) }
    exact q'.lead hk hg time hu ht

end Placements

end PricePlan

end
end SectionConjecture.LogBound.TorusLevels
