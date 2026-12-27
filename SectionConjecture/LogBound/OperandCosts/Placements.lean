import SectionConjecture.LogBound.OperandCosts.Internal
import SectionConjecture.LogBound.OperandCosts.Margin
import SectionConjecture.LogBound.TorusLevels.OperandPairs

/-!
# Placed operands at the actual calendar counts

Proof-PrescribedRows §§4, 6–8. Pass from one bank per label to
the same rounding margin at all the prescribed tests.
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

/-- The calendar and instruction counts, in the original order. -/
abbrev issuedCounts :=
  g.packetCounts P hi V (T.terms (one_lt_two.trans_le (P.two w.w)))

/-- A placed bank for each label. At H the internal reading changes
the charges of the same bank and omits both last actions. -/
structure Placements where
  main : ∀ n j, (g.issuedCounts P hi V T).start j ≤ n →
    ∀ ν y t, P.Label → Banks (T.design n j ν y t) ((g.issuedCounts P hi V T).len n j ν y)
      ((g.params i P).ordinary + (g.params i P).privateDim)
  inside : ∀ n j (hn : (g.issuedCounts P hi V T).start j ≤ n) ν y a,
    Inside (main n j hn ν y .H a)

namespace Placements

variable {g P hi V T} (A : g.Placements P hi V T)

/-- Prices measured before allocating a common rounding margin.
The test score is strict at the cutoff and independent of label. -/
structure Priced : Prop where
  room : ∀ n j, (g.issuedCounts P hi V T).start j ≤ n → ∀ ν y t,
    (T.design n j ν y t).pair.scoreBound + g.cutoff < g.env.F
  main : ∀ n j hn ν y t a, (A.main n j hn ν y t a).Fits (P.two w.w) n j g.cutoff g.env
  inside : ∀ n j hn ν y a, (A.inside n j hn ν y a).Paid (P.two w.w) n j g.env

variable {A} (u : A.Priced)

include u in
/-- The same margin at all windows and labels of a raw index. -/
theorem Priced.room_at (n j : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ((g.issuedCounts P hi V T).start j ≤ n → ∀ ν y t,
      (T.design n j ν y t).pair.scoreBound +
        (g.cutoff + δ / (units (P.two w.w) n j).R) ≤ g.env.F) :=
  OperandCosts.margin T (P.two w.w) _ (u.room n j)

/-- The choice may depend on the raw index and the calendar column. -/
def Priced.margin (n j : ℕ) := (u.room_at n j).choose

theorem Priced.positive (n j : ℕ) : 0 < u.margin n j := (u.room_at n j).choose_spec.1

theorem Priced.fits (n j : ℕ) (hn : (g.issuedCounts P hi V T).start j ≤ n) (ν y t a) :
    (A.main n j hn ν y t a).Fits (P.two w.w) n j
      (g.cutoff + u.margin n j / (units (P.two w.w) n j).R) g.env :=
  enlarge (u.main n j hn ν y t a) ((u.room_at n j).choose_spec.2 hn ν y t)

end Placements

end PricePlan

end
end SectionConjecture.LogBound.TorusLevels
