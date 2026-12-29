import SectionConjecture.LogBound.OperandCosts.Transfer

/-!
# The grids retained by a completed table

Proof-PrescribedRows §§3–4 and trmean 190–222. Completion adds
banks only where there was no entry. After both operands are
registered at the common margin, their directed grids still
use precisely the installed rows.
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
open ArchOutput OperandLetters

variable {g P hi V T} (u : Input g P hi V T)
    {n j : ℕ} (hn : (g.issuedCounts P hi V T).start j ≤ n)
    {ν : Request (2 * f.π.a) d} {y : g.Active} {a : P.Label}
    (q : (fill u).Priced) (cost : Prices g i z T.limit)
    {D₀ : Design}
    {A : Banks D₀ ((g.issuedCounts P hi V T).len n j ν y)
      ((g.params i P).ordinary + (g.params i P).privateDim)}
    (I : Inside A) {τ : LogBound.Test} (he : D₀ = T.design n j ν y τ)

/-- The margin can be set on the whole table after the physical
banks have been fixed. -/
theorem active_fits (h : u n j hn ν y τ a = some (I.entry he)) :
    A.Fits (P.two w.w) n j (g.cutoff + q.margin n j / (units (P.two w.w) n j).R) g.env := by
  apply (I.entry_fits he).mp
  rw [← fill_main u hn h]
  exact q.fits n j hn ν y τ a

variable (U₁ V₁ : ℝ) {x₀ : ℝ} (hx : |x₀| ≤ g.cutoff) (dir : Bool)

set_option maxHeartbeats 400000 in
/-- At any mesh strike the main row is the actual physical one. -/
theorem active_grid (h : u n j hn ν y τ a = some (I.entry he)) :
    gridRows (c := g.params i P) ((q.pairs cost).main n j hn ν y τ a)
      p (q.positive n j) U₁ V₁ hx dir =
    gridRows (c := g.params i P) ((active_fits u hn q I he h).price false)
      p (q.positive n j) U₁ V₁ hx dir := by
  have pt := (I.entry_fits he).mpr (active_fits u hn q I he h)
  have eq : (q.pairs cost).main n j hn ν y τ a = pt.registered T ν y τ :=
    Banks.Fits.registered_congr T ν y τ (q.fits n j hn ν y τ a) pt (fill_main u hn h)
  rw [eq]
  exact I.entry_grid (c₀ := g.params i P) T ν y τ he p (q.positive n j) U₁ V₁ hx dir pt

set_option maxHeartbeats 400000 in
/-- The same identity for the comparison without terminal actions. -/
theorem active_internal_grid (he : D₀ = T.design n j ν y .H)
    (h : u n j hn ν y .H a = some (I.entry he))
    (hi₀ : I.Paid (P.two w.w) n j g.env) :
    gridRows (c := g.params i P) ((q.pairs cost).internal n j hn ν y a)
      p (q.positive n j) U₁ V₁ hx dir =
    gridRows (c := g.params i P) ((hi₀.fits (active_fits u hn q I he h)).price false)
      p (q.positive n j) U₁ V₁ hx dir := by
  have pt := (I.entry_fits he).mpr (active_fits u hn q I he h)
  have it := (I.entry_paid he).mpr hi₀
  have eq : (q.pairs cost).internal n j hn ν y a = (it.fits pt).registered T ν y .H :=
    Banks.Fits.registered_congr T ν y .H
      ((q.inside n j hn ν y a).fits (q.fits n j hn ν y .H a)) _ (fill_inside u hn h)
  rw [eq]
  exact I.entry_internal_grid (c₀ := g.params i P) T ν y .H he p (q.positive n j) U₁ V₁ hx dir pt it

end Placements
end PricePlan

end
end SectionConjecture.LogBound.TorusLevels
