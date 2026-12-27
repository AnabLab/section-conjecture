import SectionConjecture.LogBound.OperandCosts.OneKey
import SectionConjecture.LogBound.TorusLevels.WindowBank
import SectionConjecture.LogBound.InternalSheets.RowControl
import SectionConjecture.LogBound.PeriodBoxes.DivisorMetric

/-!
# Coverage of the issued H program on its uniform bank

Trchoice 407–425 and trmean 190–268. Transport the program to the
geometric length once. Both fitted expansions are those of the one
uniform key, with its original strike and ordering.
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
  (ν : Request (2 * f.π.a) d) (y : g.Active)

private theorem banks_of_program_eq {D₀ : OperandLetters.Design} {h₁ h₂ o₀ : ℕ}
    (e : h₁ = h₂) (a : HProgram D₀ h₁ o₀ ns ds) (b : HProgram D₀ h₂ o₀ ns ds)
    (he : (e ▸ a : HProgram D₀ h₂ o₀ ns ds) = b)
    {κ M : ℝ} {hk : 2 ≤ κ} {n₀ j₀ : ℕ} {env : Envelope}
    (f₁ : a.lead.Fits hk n₀ j₀ M env) (f₂ : a.internal.Fits hk n₀ j₀ M env) :
    (e ▸ a.lead : Banks D₀ h₂ o₀) = b.lead ∧
    (e ▸ a.internal : Banks D₀ h₂ o₀) = b.internal ∧
    b.lead.Fits hk n₀ j₀ M env ∧ b.internal.Fits hk n₀ j₀ M env := by
  cases e
  cases he
  exact ⟨rfl, rfl, f₁, f₂⟩

local notation "margin" => Placements.fixedMargin (r.round.k i) η j
local notation "step" => Placements.fixedMargin_pos hη (P.two w.w) j

variable {h w₀ : ℕ} (len : (g.issuedCounts P hi V T).len n j ν y = h)
  {Λ : Type} [Fintype Λ] {m₀ : ℕ} {K α charge : ℝ}
  {allot : HSlots.Allocation ((g.params i P).ordinary + (g.params i P).privateDim) ds Λ m₀ K α charge}
  {win : Fin h → Fin w₀}
  (q : HSlots.UniformKey allot win (fun a : P.Label =>
    (len ▸ A.program n j hn ν y a : HProgram (T.design n j ν y .H) h ((g.params i P).ordinary + (g.params i P).privateDim) ns ds)))

include u room in
set_option maxHeartbeats 400000 in
/-- Project the single program identity to both banks and carry the original fits. -/
theorem Priced.uniform_banks (a : P.Label) :
    (len ▸ (A.program n j hn ν y a).lead : Banks (T.design n j ν y .H) h ((g.params i P).ordinary + (g.params i P).privateDim)) =
      (q.data a).program.lead ∧
    (len ▸ (A.program n j hn ν y a).internal : Banks (T.design n j ν y .H) h ((g.params i P).ordinary + (g.params i P).privateDim)) =
      (q.data a).program.internal ∧
    (q.data a).program.lead.Fits (P.two w.w) n j
      (g.cutoff + margin / (units (P.two w.w) n j).R) g.env ∧
    (q.data a).program.internal.Fits (P.two w.w) n j
      (g.cutoff + margin / (units (P.two w.w) n j).R) g.env :=
  banks_of_program_eq len (A.program n j hn ν y a) (q.data a).program (q.eqn a)
    (A.lead n j hn ν y a ▸ u.fixedFits room n j hn ν y .H a)
    (u.internalFits room n j hn ν y a)

set_option maxHeartbeats 400000 in
/-- Compile the two fitted expansions on the window frame of the uniform key. -/
def Priced.uniformArc (x : (g.mesh P j).mesh.Q) (dir : Bool) :
    ArcGates w.w P (g.params i P) n j h g.cutoff x g.allowance :=
  let arc := (u.fixedPairs hη room cost).packet.arc hn ⟨ν, .H, y, x, dir⟩ rfl
  let raw : ArcGates w.w P (g.params i P) n j h g.cutoff x g.allowance := len ▸ arc
  let fits := u.uniform_banks room hn ν y len q
  replaceBlocks (w := w) (P := P) raw
    (fun a => (GateBlock.AtPrice.compile (M := g.cutoff) p step
      ((fits a).2.2.1.price false) dir).gates)
    (fun a => (GateBlock.AtPrice.compile (M := g.cutoff) p step
      ((fits a).2.2.2.price false) dir).gates)

set_option maxHeartbeats 400000 in
/-- Coverage of the two uniform expansions implies coverage at the original length. -/
theorem Priced.uniform_key (roof : Roof qbar Set.univ) (b₀ : TraceBounds f.π.a)
    (x : (g.mesh P j).mesh.Q) (dir : Bool) :
    let W₀ := ((g.issuedCounts P hi V T).price n j ν y .H : ℝ)
    let issued := u.uniformArc hη room cost hn ν y len q x dir
    let arc := (u.fixedPairs hη room cost).packet.arc hn ⟨ν, .H, y, x, dir⟩ rfl
    (∃ slots : TraceRows.Slots (g.params i P) f.π.a,
      Covered (w := w.w) (R := roof) (issued.lead W₀) (issued.internal W₀) slots b₀.region
        (b₀.upper * r.round.k i) (b₀.lower * (r.round.k i : ℝ) ^ y.1.exponent) b₀.cost) →
    ∃ slots : TraceRows.Slots (g.params i P) f.π.a,
      Covered (w := w.w) (R := roof) (arc.lead W₀) (arc.internal W₀) slots b₀.region
        (b₀.upper * r.round.k i) (b₀.lower * (r.round.k i : ℝ) ^ y.1.exponent) b₀.cost := by
  intro W₀ issued arc cover
  have banks := u.uniform_banks room hn ν y len q
  exact u.one_key hη room cost hn ν y roof b₀ x dir h len
    (fun a => (q.data a).program.lead) (fun a => (q.data a).program.internal)
    (fun a => (banks a).1) (fun a => (banks a).2.1)
    (fun a => (banks a).2.2.1) (fun a => (banks a).2.2.2) cover

open InternalSheets

set_option maxHeartbeats 400000 in
/-- The region, depths and row cost used by the geometric grid cover. -/
theorem Priced.uniform_trace (roof : Roof qbar Set.univ)
    (org : Origin f.π.A f.π.a) {ι : Type} [Fintype ι] (cuts : ι → Cut f.π.A)
    (hg : 0 < f.π.a) {C c₀ : ℝ} (hC : 0 < C) (hc : 0 < c₀)
    (letters : ℕ) (rate : ℝ) (x : (g.mesh P j).mesh.Q) (dir : Bool) :
    let zone := TraceRows.SectionChart.region (Divisors.sections (Cut.divisors org cuts hg) w.w.c)
    let fee := (TraceBounds.ofControl zone hC hc (rowControl g.env.F (rowRate letters rate))).cost
    let W₀ := ((g.issuedCounts P hi V T).price n j ν y .H : ℝ)
    let issued := u.uniformArc hη room cost hn ν y len q x dir
    let arc := (u.fixedPairs hη room cost).packet.arc hn ⟨ν, .H, y, x, dir⟩ rfl
    (∃ slots : TraceRows.Slots (g.params i P) f.π.a,
      Covered (w := w.w) (R := roof) (issued.lead W₀) (issued.internal W₀) slots zone
        (C * r.round.k i) (c₀ * (r.round.k i : ℝ) ^ y.1.exponent) fee) →
    ∃ slots : TraceRows.Slots (g.params i P) f.π.a,
      Covered (w := w.w) (R := roof) (arc.lead W₀) (arc.internal W₀) slots zone
        (C * r.round.k i) (c₀ * (r.round.k i : ℝ) ^ y.1.exponent) fee := by
  intro zone fee W₀ issued arc cover
  exact u.uniform_key hη room cost hn ν y len q roof
    (TraceBounds.ofControl zone hC hc (rowControl g.env.F (rowRate letters rate))) x dir cover

end ProgramPlacements
end PricePlan
end
end SectionConjecture.LogBound.TorusLevels
