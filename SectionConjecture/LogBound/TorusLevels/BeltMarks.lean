import SectionConjecture.LogBound.TorusLevels.BeltPairs
import SectionConjecture.LogBound.TorusLevels.PacketSpecialization
import SectionConjecture.LogBound.TorusLevels.MatchedGates

/-!
# Read both registered H marks at the issued label

Use the fixed margin, before moving from the paid registrations to a
particular receiver. The two readings use one day, charge and strike.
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

variable {g P hi V T} {η : ℝ} (hη : 0 < η) (cost : Placements.Prices g i z T.limit)
    (main : ∀ n j, (g.issuedCounts P hi V T).start j ≤ n →
      ∀ ν y τ, P.Label → g.FittedAt P hi V T η n j ν y τ)
    (common : ∀ n j, (g.issuedCounts P hi V T).start j ≤ n →
      ∀ ν y, P.Label → g.FittedAt P hi V T η n j ν y .H)

open OAI.Analysis.Harmonic Schanuel Presentation Circuit CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost JointPlan Flags
open HodgeBounds.DiagramBounds ProductDisks BoundaryCosts HodgeBounds
open FinitePanels Schanuel.Pairing FullRows LeafLinks LeafPlacement LeafTemplates
open BoundaryCosts.Physical LeafGates ArchOutput
open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open ShearCalibration AnnularComparison
open Schanuel.ThermalPrice PriceChange PriceBounds
open SeedEstimates SeedEstimates.ArchSlice
open scoped Alphabet Classical Grid

local instance joinedPacketSky : InterpolationSystem := recovery.sky
attribute [local instance] WindowErrors.Arch.nonzero mask_full Sampling.full
attribute [local instance] Suite.field Suite.number Suite.finite Suite.rows Suite.cols
  Suite.inhabited MarkedRows.field MarkedRows.number MarkedRows.fintype Parameters.finite
  Counts.finite WindowPrograms.finite

variable {τ : ℕ → ℕ} {l₁ j : ℕ}

local notation "day₁" => (τ l₁)
local notation "count₁" => PricePlan.issuedCounts g P hi V T
local notation "params₁" => PricePlan.params g i P
local notation "pair₁" =>
  beltPairs (g := g) (P := P) (hi := hi) (V := V) (T := T) hη cost main common
local notation "k₁" => (r.round.k i : ℝ)
local notation "margin₁" => Placements.fixedMargin (r.round.k i) η j
local notation "delta₁" => Placements.fixedMargin_pos hη (P.two w.w) j

variable (hn : (count₁).start j ≤ day₁)
    (ν : Request (2 * f.π.a) d) (y : g.Active) (ξ : (g.mesh P j).mesh.Q) (dir : Bool)
    (obs : (params₁).Point p P.Label (Request (2 * f.π.a) d) day₁)

local notation "label₁" => Prod.fst (Prod.snd (Prod.fst (Prod.fst obs)))
local notation "key₁" => (Presc.mk ν LogBound.Test.H y ξ dir : Counts.Key count₁ P j)
local notation "arc₁" => PacketBlocks.arc (OperandPairs.packet (pair₁)) hn (key₁) rfl
local notation "len₁" => Counts.len count₁ day₁ j ν y
local notation "weight₁" => (Counts.price count₁ day₁ j ν y LogBound.Test.H : ℝ)
local notation "first₁" => MarkedCatalogue.ArcGates.lead (arc₁) (weight₁) (label₁)
local notation "second₁" => MarkedCatalogue.ArcGates.internal (arc₁) (weight₁) (label₁)
local notation "bound₁" => PricePlan.strike_bound g P ξ
local notation "rate₁" => VolumeComparison.Level.R (PriceRows.units (P.two w.w) day₁ j)
local notation "raw₁" => ((rate₁) * (ξ : ℝ))
local notation "zf₁" => Packet.atReceiver P w.w d (params₁) obs ν

variable {B₁ : Type} [Fintype B₁] {ι₁ : B₁ → Type} [∀ z, Finite (ι₁ z)]
    {J α η₀ η' : ℝ} {v : ArchSlice.Moving ι₁ (k₁) J α}
    {s₁ : SeedEstimates.Program (k₁) η' J α}
    {n₁ : ℕ} {M : Reg ℕ} {P₁ : ℕ} [NeZero P₁] {d₁ : ℕ → ℕ} [∀ i, NeZero (d₁ i)]
    {R : Type} {m₁ m' : Menu} {hm : v.prep.meal.menu = m₁} {hm' : s₁.prep.meal.menu = m'}
    {t₁ C ζ : ℝ} {r₁ : R → List ℝ} {fit : Fits (Sum.elim (pairSites (k₁) m₁ m') r₁) t₁}
    {F : SignalTerms.Tree R} {q : ℕ} {hc₁ : 0 < C} {K : ℝ} {hz : 0 < ζ}
    {D₁ : DigitLayout (v.page η₀ n₁) M (scalarPage s₁ n₁) (pairSites (k₁) m₁ m') r₁}
    {hw₁ : ((v.page η₀ n₁).prod (M.prod (scalarPage s₁ n₁))).Dyadic}

local notation "design₁" => pairDesign fit F q hc₁ K hz

set_option maxHeartbeats 400000 in
variable (arc base : BeltRows v η₀ s₁ n₁ M P₁ d₁ hm hm' fit F q hc₁ K hz D₁ hw₁
      day₁ (params₁) (len₁) (P.two w.w) j g.cutoff (margin₁) g.env)
    (hd : design₁ = T.design day₁ j ν y .H)
    (lead : main day₁ j hn ν y .H (label₁) = arc.atDesign hd)
    (inside : common day₁ j hn ν y (label₁) = base.atDesign hd)

include lead inside in
set_option maxHeartbeats 400000 in
/-- Both marks at the label of this observation. The equalities of fitted
banks can be supplied after changing the presentations of the occurrences
using `BeltRows.observed_atDesign`. Only the marked rows are transported. -/
theorem beltPairs_marks :
    first₁ = (arc.compiled p (delta₁) dir).marked g.allowance (weight₁) (bound₁) ∧
    second₁ = (base.compiled p (delta₁) dir).marked g.allowance (weight₁) (bound₁) := by
  have h₁ := beltPairs_first (g := g) (P := P) (hi := hi) (V := V) (T := T)
    hη cost main common hn ν y ξ dir (label₁)
  have h₂ := beltPairs_second (g := g) (P := P) (hi := hi) (V := V) (T := T)
    hη cost main common hn ν y ξ dir (label₁)
  rw [lead] at h₁
  rw [inside] at h₂
  have ha := h₁.trans (arc.atDesign_compiled hd p (delta₁) dir)
  have hb := h₂.trans (base.atDesign_compiled hd p (delta₁) dir)
  exact ⟨congrArg (fun m => GateBlock.marked m g.allowance (weight₁) (bound₁)) ha,
    congrArg (fun m => GateBlock.marked m g.allowance (weight₁) (bound₁)) hb⟩

end PricePlan
end
end SectionConjecture.LogBound.TorusLevels
