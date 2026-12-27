import SectionConjecture.LogBound.OperandCosts.FixedGrid
import SectionConjecture.LogBound.OperandCosts.Retained

/-!
# Covers on the retained table with a prescribed grid

Trmean 190–222 and trchoice 371–425. The physical trace estimate
suffices on retained frames. At missing entries the fixed grid is
the same on the two H blocks, so the identity cover applies.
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
open InternalSheets PeriodBoxes

variable {g P hi V T} {τ : ℕ → ℕ} {S : ℕ → Set ℕ}
  {v : ∀ j l, l ∈ S j → Frame g P hi V T (τ l) j}
  {u : Input g P hi V T} {μ : Ultrafilter ℕ}
  (cost : Prices g i z T.limit) {η : ℝ} (hη : 0 < η) (room : g.ScoreRoom T η)

/-- On a missing H entry the two registered pairs at the prescribed step are identical. -/
theorem fill_idle_fixedPairs (q : (fill u).Priced) {n j : ℕ}
    (hn : (g.issuedCounts P hi V T).start j ≤ n)
    {ν : Request (2 * f.π.a) d} {y : g.Active} {a : P.Label}
    (hu : u n j hn ν y .H a = none) :
    (q.fixedPairs hη room cost).main n j hn ν y .H a =
      (q.fixedPairs hη room cost).internal n j hn ν y a :=
  Banks.Fits.registered_congr T ν y .H (q.fixedFits room n j hn ν y .H a)
    ((q.inside n j hn ν y a).fits (q.fixedFits room n j hn ν y .H a))
    (fill_idle_inside u hn hu).symm

/-- Rounding at the prescribed step, choosing either direction and striking the gate
preserve the equality of the two H lists on an unused day. -/
theorem fill_idle_fixedArc (q : (fill u).Priced) {n j : ℕ}
    (hn : (g.issuedCounts P hi V T).start j ≤ n)
    (e : (g.issuedCounts P hi V T).Key P j) (he : e.test = .H)
    (hu : ∀ a, u n j hn e.ν e.alt .H a = none) (W : ℝ) :
    let x := (q.fixedPairs hη room cost).packet.arc hn e he
    x.lead W = x.internal W := by
  rcases e with ⟨ν, t, y, x, dir⟩
  change t = .H at he
  subst t
  intro arc
  funext a
  let F (u₀ : g.PairAt P hi V (T.terms (one_lt_two.trans_le (P.two w.w))) n j ν y .H
      (fixedMargin (r.round.k i) η j)) :=
    (GateBlock.AtPrice.compile p (fixedMargin_pos hη (P.two w.w) j) u₀ dir).gates.marked
      g.allowance W (g.strike_bound P x)
  exact congrArg F (fill_idle_fixedPairs cost hη room q hn (hu a))

/-- The arc and internal lists on every label at an unused address have a common
constant cover, with the terms rounded at the prescribed step of the replica. -/
theorem fill_idle_fixedCovered (q : (fill u).Priced) {n j : ℕ}
    (hn : (g.issuedCounts P hi V T).start j ≤ n)
    {ι : Type} [Fintype ι] (D₀ : Divisors f.π.A f.π.a ι)
    (slots : TraceRows.Slots (g.params i P) f.π.a)
    (hU : w.U ⊆ TraceRows.good D₀.M)
    (e : (g.issuedCounts P hi V T).Key P j) (he : e.test = .H)
    (hu : ∀ a, u n j hn e.ν e.alt .H a = none) (W₀ : ℝ)
    {K L M N A : ℝ} (hr : (D₀.sections w.w.c).region.ContainsBoth K L)
    {m₀ : ℕ} (hm : T.limit ≤ m₀) (hN : (m₀ : ℝ) + 2 ≤ N) (hA : g.env.F ≤ A)
    (hcost : let b := rowControl N (rowRate m₀ A)
             3 * b + b ^ 3 ≤ M) :
    let arc := (q.fixedPairs hη room cost).packet.arc hn e he
    Covered (R := Y) (w := w.w) (arc.lead W₀) (arc.internal W₀) slots
      (D₀.sections w.w.c).region K L M := by
  have heq := fill_idle_fixedArc cost hη room q hn e he hu W₀
  dsimp only at heq ⊢
  rw [← heq]
  rcases e with ⟨ν, k₀, y, x, dir⟩
  change k₀ = .H at he
  subst k₀
  let B₀ := (T.design n j ν y .H).pair
  let S := signal (r.round.k i) j
  let δ := fixedMargin (r.round.k i) η j
  have hδ : 0 < δ := fixedMargin_pos hη (P.two w.w) j
  let blocks := fun a => (GateBlock.AtPrice.compile p hδ
    ((q.fixedFits room n j hn ν y .H a).registered T ν y .H) dir).gates
  refine covered_idle_gates (R := Y)
    (alignTerm p δ (B₀.term S (!dir))) (alignTerm p δ (B₀.term S dir))
    (align p δ (B₀.radius S (!dir))) (align p δ (B₀.radius S dir))
    D₀ blocks g.allowance W₀ (g.strike_bound P x) slots hU hr
    ((Idle.size T ν y .H p (P.two w.w) n j δ dir).trans hm) hN (fun _ => hA) hcost ?_
  intro a l
  exact Idle.compiled_rows T ν y .H p hδ (q.fixedFits room n j hn ν y .H a)
    (fill_idle u hn (hu a)) dir l

/-- Pass from one retained physical frame at a time to the full
table at the prescribed step for each replica. -/
theorem Realizes.fixed_covers (h : Realizes v u μ)
    (q : (fill u).Priced)
    {ι : Type} [Fintype ι] (D₀ : Divisors f.π.A f.π.a ι)
    (slots : TraceRows.Slots (g.params i P) f.π.a)
    (hU : w.U ⊆ TraceRows.good D₀.M) {b₀ : TraceBounds f.π.a}
    (hreg : b₀.region = (D₀.sections w.w.c).region)
    (hr : ∀ a σ, r.window.admits a σ →
      b₀.region.ContainsBoth (b₀.upper * r.round.k i) (b₀.lower * (r.round.k i : ℝ) ^ σ))
    {m₀ : ℕ} {N A : ℝ} (hm : T.limit ≤ m₀) (hN : (m₀ : ℝ) + 2 ≤ N) (hA : g.env.F ≤ A)
    (hcost : let b := rowControl N (rowRate m₀ A)
             3 * b + b ^ 3 ≤ b₀.cost)
    (active : ∀ j l (hl : l ∈ S j), Agrees v u j l hl →
      ∀ (hn : (g.issuedCounts P hi V T).start j ≤ τ l)
      (e : (g.issuedCounts P hi V T).Key P j) (he : e.test = .H),
      let arc := (q.fixedPairs hη room cost).packet.arc hn e he
      let W := ((g.issuedCounts P hi V T).price (τ l) j e.ν e.alt e.test : ℝ)
      ∃ slots : TraceRows.Slots (g.params i P) f.π.a, Covered (w := w.w) (R := Y)
        (arc.lead W) (arc.internal W) slots b₀.region (b₀.upper * r.round.k i)
          (b₀.lower * (r.round.k i : ℝ) ^ e.alt.1.exponent) b₀.cost) :
    (q.fixedPairs hη room cost).packet.Covers Y b₀ := by
  intro n j hn e he
  by_cases hs : ∃ a A, u n j hn e.ν e.alt .H a = some A
  · obtain ⟨a, A, ha⟩ := hs
    obtain ⟨l, hl, rfl, hmatch⟩ := h.active n j hn _ _ _ a A ha
    exact active j l hl hmatch hn e he
  have hu : ∀ a, u n j hn e.ν e.alt .H a = none := fun a =>
    Option.eq_none_iff_forall_ne_some.mpr fun A ha => hs ⟨a, A, ha⟩
  have h₀ := hr _ _ e.alt.1.admitted
  intro arc W
  refine ⟨slots, ?_⟩
  rw [hreg] at h₀ ⊢
  exact fill_idle_fixedCovered cost hη room q hn D₀ slots hU e he hu W h₀ hm hN hA hcost

end Placements
end PricePlan
end
end SectionConjecture.LogBound.TorusLevels
