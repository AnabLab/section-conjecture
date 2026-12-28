import SectionConjecture.LogBound.OperandCosts.ProgramPairs

/-!
# Recover the two ordered sheets of the H program after grid installation

Trmean 190–205. At the internal H row use the separately installed
common expansion. Reversing the price exchanges the two terms and the
last gates of each sheet before the strike.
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
    (e : (g.issuedCounts P hi V T).Key P j) (ℓ : P.Label)
    (v : Fin ((g.issuedCounts P hi V T).len n j e.ν e.alt))

/-- The sheet at a main entry of the installed program. -/
theorem Priced.packet_main_sheet :
    (((u.fixedPairs hη room cost).packet.main n j hn e ℓ).gates.rows v) =
      (((A.main n j hn e.ν e.alt e.test ℓ).row v).sheet
        (signal (r.round.k i) j) (!e.order)).data.rounded p
          (Placements.fixedMargin (r.round.k i) η j) := by
  rcases e with ⟨ν, k₀, y, x, dir⟩
  cases dir <;> rfl

/-- The received negative H price uses the second expansion, in
the very same direction and at the original margin. -/
theorem Priced.packet_internal_sheet (ν : Request (2 * f.π.a) d) (y : g.Active)
    (x : (g.mesh P j).mesh.Q) (dir : Bool)
    (i₀ : Fin ((g.issuedCounts P hi V T).len n j ν y)) :
    (((u.fixedPairs hη room cost).packet.internal n j hn ⟨ν, .H, y, x, dir⟩ rfl ℓ).gates.rows i₀) =
      ((((A.program n j hn ν y ℓ).internal).row i₀).sheet
        (signal (r.round.k i) j) (!dir)).data.rounded p
          (Placements.fixedMargin (r.round.k i) η j) := by
  cases dir <;> rfl

end ProgramPlacements
end PricePlan
end
end SectionConjecture.LogBound.TorusLevels
