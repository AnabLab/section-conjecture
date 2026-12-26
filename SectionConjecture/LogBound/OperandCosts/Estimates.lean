import SectionConjecture.LogBound.OperandCosts.Pairs
import SectionConjecture.LogBound.OperandCosts.Labels

/-!
# Both depth estimates for the installed operands

Proof-PrescribedRows §§6–8. Combine ordinary and lead estimates
at the exact orders used by the calendar.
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

/-- Point, seed and terminal charges on each label. At H, pass to
the ordinary depth test on the internal bank. The bounds need only
apply on a tail depending on the label. -/
structure Estimates : Prop where
  common : ∀ j ν y t, t ≠ LogBound.Test.H → ∀ a : P.Label,
    ∃ C₁ C₂ : ℝ, ∀ᶠ n in atTop, ∀ hn : (g.issuedCounts P hi V T).start j ≤ n,
      Common (A.main n j hn ν y t a) g.env.F (commonHeight w.w P) y.1.exponent
        cost.growth C₁ C₂ (OperandPairs.orders hn y)
  arc : ∀ j ν y (a : P.Label),
    ∃ C₁ C₂ : ℝ, ∀ᶠ n in atTop, ∀ hn : (g.issuedCounts P hi V T).start j ≤ n,
      OperandCosts.Lead (A.main n j hn ν y .H a) g.env.F r.window.toBand
        y.1.val.val.1 y.1.exponent cost.growth C₁ C₂ (OperandPairs.orders hn y) ∧
      Common (A.inside n j hn ν y a).banks g.env.F (commonHeight w.w P)
        y.1.exponent cost.growth C₁ C₂ (OperandPairs.orders hn y)

variable {A cost} (u : A.Priced)

/-- Install the per-label bounds at both orders and all the marks.
The resulting depth constants do not vary with the raw index. -/
theorem Priced.depths [Fintype P.Label] (h : A.Estimates cost) : (u.pairs cost).Depths := by
  have hg := zero_lt_one.trans_le cost.one
  have hH := zero_lt_one.trans_le (one_le_commonHeight w.w P)
  apply OperandPairs.Depths.of_labels
  · intro j ν y t ht a
    obtain ⟨C₁, C₂, hC⟩ := h.common j ν y t ht a
    refine ⟨C₁, C₂, ?_⟩
    filter_upwards [hC] with n hn hstart
    exact ordinary_depths T ν y t (u.fits n j hstart ν y t a) hg hH (hn hstart)
  · intro j ν y a
    obtain ⟨C₁, C₂, hC⟩ := h.arc j ν y a
    refine ⟨C₁, C₂, ?_⟩
    filter_upwards [hC] with n hn hstart
    have l := u.fits n j hstart ν y .H a
    exact ⟨lead_depths T ν y .H l hg (hn hstart).1,
      ordinary_depths T ν y .H ((u.inside n j hstart ν y a).fits l) hg hH (hn hstart).2⟩

/-- The same estimates suffice after compiling the packet table. -/
theorem Priced.packet_depths [Fintype P.Label] (h : A.Estimates cost) :
    (u.pairs cost).packet.Depths :=
  (u.pairs cost).depths (u.depths h)

end Placements

end PricePlan

end
end SectionConjecture.LogBound.TorusLevels
