import SectionConjecture.LogBound.TorusLevels.OperandPairs
import SectionConjecture.LogBound.TorusLevels.InternalLists

/-!
# Scores of the receiver family at the retained square indices

Trchoice 407–425 and trsync 165–176. The level installed in the
packet is integral, and its strike mesh uses the same grid as the
two rounded operands. Use the second operand pair at H.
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

attribute [local instance] Suite.field Suite.number Suite.finite Suite.rows Suite.cols
  Suite.inhabited MarkedRows.field MarkedRows.number MarkedRows.fintype Parameters.finite

namespace OperandPairs

variable {g P hi V T} (b : g.OperandPairs P hi V T)
  {C₀ : ℝ} {b₀ : TraceBounds f.π.a}
  (h : b.packet.Covers Y b₀) (hp : (b.packet.gates h).Prices)
  (ht : b₀.Ready w.w r E D B U.W t i C₀) (hc : C₀ ≤ g.env.C)
  {n j : ℕ} (hn : (g.packetCounts P hi V T).start j ≤ n)
  (e : (g.packetCounts P hi V T).Key P j) (ℓ : P.Label)

set_option maxHeartbeats 400000 in
/-- The columns of either registered sign have exact scores on the
retained grid, for every direction and strike. -/
theorem hub_scored [HasFullValueGroup] (pool : Fountain p) (hs : IsSquare (n + 1))
    (sign : Bool) (v : Fin ((g.packetCounts P hi V T).len n j e.ν e.alt)) :
    let a := (b.packet.gates h).programs ht hc hp
    let level := a.internalLevel hn e
    let rows := a.internalRows hn e ℓ
    let F := rows.receiver (g.params i P) pool ((a.three j).trans hn) level sign
    ((rows.suite sign).T v).Scored (.frost .full) ((g.params i P).charge n level.val)
      0 (pool.deluge.ι ∘ F.w v) := by
  intro a level rows F
  have eq : level.val = (g.modes P hi).level e.alt.1 := by
    unfold level WindowPrograms.internalLevel
    split
    · rename_i he
      exact ((b.packet.gates h).five ht hc n j hn e he).mode
    · rfl
  have hw := ((g.modes P hi).weight e.alt.1.val).2
  refine MarkedRows.scored (c := g.params i P) (pool := pool) (l := level.val)
    (q := e.strike) rows sign hs ?_ ?_ v
  · rw [eq]
    exact g.strike P hi e.alt.1 j e.strike.property
  · rw [eq]
    intro v'
    have hl := zero_lt_one.trans_le hw.1
    by_cases he : e.test = .H
    · let installed := (b.packet.gates h).five ht hc n j hn e he
      rw [show rows = installed.entry.internal ℓ from dite_eq_left he, installed.internal]
      exact b.internal_scores hn e he hl hw.2 ℓ v'
    · rw [show rows = (a.four n j hn e he).rows ℓ from dite_eq_right he]
      exact b.main_scores hn e hl hw.2 ℓ v'

/-- At the positive H window use the lead scores at the charge
named by the original five-term entry, before padding. -/
theorem lead_scored [HasFullValueGroup] (pool : Fountain p) (hs : IsSquare (n + 1))
    (he : e.test = .H) (v : Fin ((g.packetCounts P hi V T).len n j e.ν e.alt)) :
    let W := ((g.packetCounts P hi V T).price n j e.ν e.alt e.test : ℝ)
    let rows := (b.packet.arc hn e he).lead W ℓ
    let u := ((b.packet.gates h).programs ht hc hp).five n j hn e he
    let θ := (r.round.k i : ℝ) ^ u.α * tick n
    let test := (rows.suite true).T v
    test.Scored (.frost .full) θ 0 (pool.deluge.ι ∘ frostScalars p test.score θ) := by
  intro W rows u θ test
  let installed := (b.packet.gates h).five ht hc n j hn e he
  have hw := (g.modes P hi).weight e.alt.1.val
  have eq : θ = (g.params i P).charge n ((g.modes P hi).level e.alt.1) := by
    change (r.round.k i : ℝ) ^ installed.entry.α * tick n = _
    rw [installed.alpha]
    exact congrArg (· * tick n) hw.1.symm
  rw [eq]
  exact rows.scored (c := g.params i P) (pool := pool) (l := (g.modes P hi).level e.alt.1)
    (q := e.strike) true hs (g.strike P hi e.alt.1 j e.strike.property)
    (b.main_scores hn e (zero_lt_one.trans_le hw.2.1) hw.2.2 ℓ) v

end OperandPairs
end PricePlan
end
end SectionConjecture.LogBound.TorusLevels
