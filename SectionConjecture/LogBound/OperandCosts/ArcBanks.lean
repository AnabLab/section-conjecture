import SectionConjecture.LogBound.OperandCosts.ProgramPairs
import SectionConjecture.LogBound.OperandCosts.Idle

/-!
# The two compiled blocks of the issued H key

Trmean 190–268. Retain the physical program at the original label
through registration, rounding, and the choice of order on the grid.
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

namespace ProgramPlacements

variable {g P hi V T} {ns ds : ℕ} [NeZero ns] [NeZero ds]
  (A : g.ProgramPlacements P hi V T ns ds)

variable {A} (u : A.Priced) {η : ℝ} (hη : 0 < η) (room : g.ScoreRoom T η)
  (cost : Placements.Prices g i z T.limit)

attribute [local instance] Banks.finite Banks.ports Banks.field Banks.number

variable {n j : ℕ} (hn : (g.issuedCounts P hi V T).start j ≤ n)
  (ν : Request (2 * f.π.a) d) (y : g.Active) (a : P.Label)

local notation "key" => A.program n j hn ν y a
local notation "margin" => Placements.fixedMargin (r.round.k i) η j
local notation "step" => Placements.fixedMargin_pos hη (P.two w.w) j

set_option maxHeartbeats 400000 in
/-- The actual two blocks at one label. The bank identities may
use the uniform frame of the issued program, with the two different
sets of variables on its lead and internal side. -/
def Priced.ArcBanks : Prop :=
  ∀ (x : (g.mesh P j).mesh.Q) (dir : Bool)
    {B₁ B₂ : Banks (T.design n j ν y .H) ((g.issuedCounts P hi V T).len n j ν y)
      ((g.params i P).ordinary + (g.params i P).privateDim)}
    (_h₁ : (key).lead = B₁) (_h₂ : (key).internal = B₂)
    (f₁ : B₁.Fits (P.two w.w) n j (g.cutoff + margin / (units (P.two w.w) n j).R) g.env)
    (f₂ : B₂.Fits (P.two w.w) n j (g.cutoff + margin / (units (P.two w.w) n j).R) g.env),
    let arc := (u.fixedPairs hη room cost).packet.arc hn ⟨ν, .H, y, x, dir⟩ rfl
    arc.first a = (GateBlock.AtPrice.compile (M := g.cutoff) p step (f₁.price false) dir).gates ∧
    arc.second a = (GateBlock.AtPrice.compile (M := g.cutoff) p step (f₂.price false) dir).gates

include u room cost hη in
set_option maxHeartbeats 400000 in
/-- Read the two bank identities at the actual price and the issued mesh point. -/
theorem Priced.fixed_arc_banks : u.ArcBanks hη room cost hn ν y a := by
  intro x dir B₁ B₂ h₁ h₂ f₁ f₂ arc
  let f (p₁ : g.PairAt P hi V (T.terms (one_lt_two.trans_le (P.two w.w))) n j ν y .H margin) :=
    (GateBlock.AtPrice.compile p step p₁ dir).gates
  have a₁ := congrArg f (Banks.Fits.registered_congr T ν y .H
    (u.fixedFits room n j hn ν y .H a) f₁ ((A.lead n j hn ν y a).trans h₁))
  have a₂ := congrArg f (Banks.Fits.registered_congr T ν y .H
    (u.internalFits room n j hn ν y a) f₂ h₂)
  exact ⟨a₁, a₂⟩

/-- Change only the two families of blocks, retaining the original key and weights. -/
def replaceBlocks {v : Parameters} {n j h : ℕ} {M q A : ℝ}
    (gates : ArcGates w.w P v n j h M q A) (lead common : Blocks w.w P v n j h M) :
    ArcGates w.w P v n j h M q A :=
  { gates with first := lead, second := common }

private theorem replaceBlocks_eq {v : Parameters} {n j h : ℕ} {M q A : ℝ}
    (gates : ArcGates w.w P v n j h M q A) (lead common : Blocks w.w P v n j h M)
    (h₁ : ∀ l, gates.first l = lead l) (h₂ : ∀ l, gates.second l = common l) :
    replaceBlocks gates lead common = gates := by
  rw [← funext h₁, ← funext h₂]
  rfl

set_option maxHeartbeats 400000 in
/-- The joint bank identity with the original strike and weights. -/
def Priced.BankArc : Prop :=
  ∀ (x : (g.mesh P j).mesh.Q) (dir : Bool)
    {B₁ B₂ : P.Label → Banks (T.design n j ν y .H) ((g.issuedCounts P hi V T).len n j ν y)
      ((g.params i P).ordinary + (g.params i P).privateDim)}
    (_h₁ : ∀ a, (A.program n j hn ν y a).lead = B₁ a)
    (_h₂ : ∀ a, (A.program n j hn ν y a).internal = B₂ a)
    (f₁ : ∀ a, (B₁ a).Fits (P.two w.w) n j (g.cutoff + margin / (units (P.two w.w) n j).R) g.env)
    (f₂ : ∀ a, (B₂ a).Fits (P.two w.w) n j (g.cutoff + margin / (units (P.two w.w) n j).R) g.env),
    let arc := (u.fixedPairs hη room cost).packet.arc hn ⟨ν, .H, y, x, dir⟩ rfl
    replaceBlocks (w := w) (P := P) arc
      (fun a => (GateBlock.AtPrice.compile (M := g.cutoff) p step ((f₁ a).price false) dir).gates)
      (fun a => (GateBlock.AtPrice.compile (M := g.cutoff) p step ((f₂ a).price false) dir).gates) =
      arc

set_option maxHeartbeats 400000 in
/-- Replace the two blocks together in the issued key. -/
theorem Priced.bankArc_eq : u.BankArc hη room cost hn ν y := by
  intro x dir B₁ B₂ h₁ h₂ f₁ f₂ arc
  have h (l : P.Label) :=
    u.fixed_arc_banks hη room cost hn ν y l x dir (h₁ l) (h₂ l) (f₁ l) (f₂ l)
  exact replaceBlocks_eq (w := w) (P := P) arc _ _ (fun l => (h l).1) (fun l => (h l).2)

end ProgramPlacements
end PricePlan
end
end SectionConjecture.LogBound.TorusLevels
