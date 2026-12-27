import SectionConjecture.LogBound.OperandCosts.ArcBanks

/-!
# Coverage at a single issued H key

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

local notation "margin" => Placements.fixedMargin (r.round.k i) η j
local notation "step" => Placements.fixedMargin_pos hη (P.two w.w) j
set_option maxHeartbeats 400000 in
/-- Use the two fitted banks at the chart's prescribed length.
Only the original strike and the given order are tested. -/
def Priced.OneKey (roof : Roof qbar Set.univ) (b₀ : TraceBounds f.π.a) : Prop :=
  let D₀ := T.design n j ν y .H
  let o₀ := (g.params i P).ordinary + (g.params i P).privateDim
  let W₀ := ((g.issuedCounts P hi V T).price n j ν y .H : ℝ)
  ∀ (x : (g.mesh P j).mesh.Q) (dir : Bool) (h : ℕ) (len : ((g.issuedCounts P hi V T).len n j ν y) = h)
    (B₁ B₂ : P.Label → Banks D₀ h o₀)
    (_h₁ : ∀ a, (len ▸ (A.program n j hn ν y a).lead : Banks D₀ h o₀) = B₁ a)
    (_h₂ : ∀ a, (len ▸ (A.program n j hn ν y a).internal : Banks D₀ h o₀) = B₂ a)
    (f₁ : ∀ a, (B₁ a).Fits (P.two w.w) n j (g.cutoff + margin / (units (P.two w.w) n j).R) g.env)
    (f₂ : ∀ a, (B₂ a).Fits (P.two w.w) n j (g.cutoff + margin / (units (P.two w.w) n j).R) g.env),
    let arc := (u.fixedPairs hη room cost).packet.arc hn ⟨ν, .H, y, x, dir⟩ rfl
    let raw : ArcGates w.w P (g.params i P) n j h g.cutoff x g.allowance := len ▸ arc
    let issued := replaceBlocks (w := w) (P := P) raw
      (fun a => (GateBlock.AtPrice.compile (M := g.cutoff) p step ((f₁ a).price false) dir).gates)
      (fun a => (GateBlock.AtPrice.compile (M := g.cutoff) p step ((f₂ a).price false) dir).gates)
    (∃ slots : TraceRows.Slots (g.params i P) f.π.a,
      Covered (w := w.w) (R := roof) (issued.lead W₀) (issued.internal W₀) slots b₀.region
        (b₀.upper * r.round.k i) (b₀.lower * (r.round.k i : ℝ) ^ y.1.exponent) b₀.cost) →
    ∃ slots : TraceRows.Slots (g.params i P) f.π.a,
      Covered (w := w.w) (R := roof) (arc.lead W₀) (arc.internal W₀) slots b₀.region
        (b₀.upper * r.round.k i) (b₀.lower * (r.round.k i : ℝ) ^ y.1.exponent) b₀.cost

set_option maxHeartbeats 400000 in
/-- Discharge the original packet comparison from its two physical lists. -/
theorem Priced.one_key (roof : Roof qbar Set.univ) (b₀ : TraceBounds f.π.a) :
    u.OneKey hη room cost hn ν y roof b₀ := by
  unfold Priced.OneKey
  intro D₀ o₀ W₀ x dir h len
  subst h
  intro B₁ B₂ h₁ h₂ f₁ f₂ arc raw issued cover
  let test := fun a :
      ArcGates w.w P (g.params i P) n j ((g.issuedCounts P hi V T).len n j ν y) g.cutoff x g.allowance =>
    ∃ slots : TraceRows.Slots (g.params i P) f.π.a,
      Covered (w := w.w) (R := roof) (a.lead W₀) (a.internal W₀) slots b₀.region
        (b₀.upper * r.round.k i) (b₀.lower * (r.round.k i : ℝ) ^ y.1.exponent) b₀.cost
  exact Eq.mp (congrArg test (u.bankArc_eq hη room cost hn ν y x dir h₁ h₂ f₁ f₂)) cover

end ProgramPlacements
end PricePlan
end
end SectionConjecture.LogBound.TorusLevels
