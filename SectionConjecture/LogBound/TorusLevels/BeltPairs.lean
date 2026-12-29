import SectionConjecture.LogBound.OperandCosts.FixedGrid
import SectionConjecture.LogBound.PriceChange.BeltForms

/-!
# Register the two physical H banks on a common grid

Trmean 190–222 and Proof-PrescribedRows §§4, 6–8. Both lists are
priced on the same prescription before the choice of order and
strike. The two banks can have distinct variables and placements.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound

noncomputable section

open Filter OAI.Analysis.Harmonic OAI.NumberTheory.Transcendence
open PeriodBounds VolumeComparison Puiseux Groups
open Schanuel Presentation Circuit CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost Construction JointPlan Flags
open HodgeBounds.DiagramBounds ProductDisks BoundaryCosts HodgeBounds
open FinitePanels Schanuel.Pairing FullRows LeafLinks LeafPlacement LeafTemplates
open BoundaryCosts.Physical LeafGates ArchOutput
open scoped Alphabet Classical OAI.Analysis.Harmonic

local instance beltPairsSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

namespace SeedEstimates.ArchSlice

open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open ShearCalibration AnnularComparison
open Schanuel.ThermalPrice PriceChange PriceBounds
open scoped Grid

attribute [local instance] mask_full Sampling.full

open OperandSheets CostedLists PriceRows MarkedCatalogue
open OperandLetters PlacementMean RowLaws InternalSheets TraceCharts Topology
open MovingGates SignedSamples Pivot TraceRows

variable {B : Type} [Fintype B] {ι : B → Type} [∀ z, Finite (ι z)]
    {k J α η' : ℝ} (v : Moving ι k J α) (η : ℝ) (s : Program k η' J α)
    (n : ℕ) (M : Reg ℕ) (P : ℕ) [NeZero P] (d : ℕ → ℕ) [∀ i, NeZero (d i)]
    {R : Type} {m m' : Menu} (hm : v.prep.meal.menu = m) (hm' : s.prep.meal.menu = m')
    {t C ζ : ℝ} {r : R → List ℝ} (fit : Fits (Sum.elim (pairSites k m m') r) t)
    (F : SignalTerms.Tree R) (q : ℕ) (hc : 0 < C) (K : ℝ) (hz : 0 < ζ)
    (D : DigitLayout (v.page η n) M (scalarPage s n) (pairSites k m m') r)
    (hw : ((v.page η n).prod (M.prod (scalarPage s n))).Dyadic)
    (i : ℕ)


variable {v η s n M P d hm hm' fit F q hc K hz D hw i}
    {c₀ : RowLaws.Parameters} {hk : 2 ≤ k} {j N : ℕ} {cap δ : ℝ} {env : Envelope}

namespace BeltRows

variable (a : BeltRows v η s n M P d hm hm' fit F q hc K hz D hw i c₀ N hk j cap δ env)
    {D₁ : OperandLetters.Design} (hd : pairDesign fit F q hc K hz = D₁)

/-- Put one collected list on the prescribed design, retaining both
last gates and the original payment. Use this once for each list. -/
def atDesign :
    {A : Banks D₁ N (c₀.ordinary + c₀.privateDim) //
      A.Fits hk i j (cap + δ / (units hk i j).R) env} := by
  cases hd
  exact ⟨lastRows (c₀ := c₀) v η s n M P d hm hm' fit F q hc K hz D hw i
    a.p a.b a.φ a.u a.S a.last a.slot a.wind a.shift a.order a.ξ a.T, a.paid⟩

/-- The physical compiled block survives identification of the design. -/
theorem atDesign_compiled (p₀ : ℕ) [Fact p₀.Prime] (hδ : 0 < δ) (dir : Bool) :
    (GateBlock.AtPrice.compile (M := cap) p₀ hδ ((a.atDesign hd).2.price false) dir).gates =
      a.compiled p₀ hδ dir := by
  cases hd
  rfl

end BeltRows
end SeedEstimates.ArchSlice
end
end SectionConjecture.LogBound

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

/-- An actual bank paid at this calendar length, with room for both
orders on the prescribed grid. -/
abbrev FittedAt (η : ℝ) (n j : ℕ) (ν : Request (2 * f.π.a) d) (y : g.Active)
    (τ : LogBound.Test) :=
  {A : Banks (T.design n j ν y τ) ((g.issuedCounts P hi V T).len n j ν y)
      ((g.params i P).ordinary + (g.params i P).privateDim) //
    A.Fits (P.two w.w) n j (g.cutoff + Placements.fixedMargin (r.round.k i) η j /
      (units (P.two w.w) n j).R) g.env}

variable {g P hi V T} {η : ℝ} (hη : 0 < η) (cost : Placements.Prices g i z T.limit)
    (main : ∀ n j, (g.issuedCounts P hi V T).start j ≤ n →
      ∀ ν y τ, P.Label → g.FittedAt P hi V T η n j ν y τ)
    (common : ∀ n j, (g.issuedCounts P hi V T).start j ≤ n →
      ∀ ν y, P.Label → g.FittedAt P hi V T η n j ν y .H)

/-- Register the main banks and a separately paid common bank at H.
Neither bank has seen the mesh address or the order of the reading. -/
def beltPairs :
    g.OperandPairs P hi V (T.terms (one_lt_two.trans_le (P.two w.w))) where
  margin _ j := Placements.fixedMargin (r.round.k i) η j
  positive _ j := Placements.fixedMargin_pos hη (P.two w.w) j
  main n j hn ν y τ a := (main n j hn ν y τ a).2.registered T ν y τ
  internal n j hn ν y a := (common n j hn ν y a).2.registered T ν y .H
  growth := cost.growth
  one := cost.one
  logarithm := cost.logarithm
  fee := cost.fee

variable {n j : ℕ} (hn : (g.issuedCounts P hi V T).start j ≤ n)
    (ν : Request (2 * f.π.a) d) (y : g.Active) (ξ : (g.mesh P j).mesh.Q)
    (dir : Bool) (a : P.Label)

/-- The first gate is compiled from the lead bank with its actual last actions. -/
theorem beltPairs_first :
    (PacketBlocks.arc (OperandPairs.packet
      (beltPairs (g := g) (P := P) (hi := hi) (V := V) (T := T) hη cost main common))
      hn (⟨ν, .H, y, ξ, dir⟩) rfl).first a = (GateBlock.AtPrice.compile (M := g.cutoff) p
      (Placements.fixedMargin_pos hη (P.two w.w) j)
      ((main n j hn ν y .H a).2.price false) dir).gates := rfl

/-- The second gate is compiled from the common list at the same margin.
For a collected list, compose each equality with BeltRows.atDesign_compiled. -/
theorem beltPairs_second :
    (PacketBlocks.arc (OperandPairs.packet
      (beltPairs (g := g) (P := P) (hi := hi) (V := V) (T := T) hη cost main common))
      hn (⟨ν, .H, y, ξ, dir⟩) rfl).second a = (GateBlock.AtPrice.compile (M := g.cutoff) p
      (Placements.fixedMargin_pos hη (P.two w.w) j)
      ((common n j hn ν y a).2.price false) dir).gates := rfl

end PricePlan
end
end SectionConjecture.LogBound.TorusLevels
