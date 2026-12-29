import SectionConjecture.LogBound.OperandCosts.Placements
import SectionConjecture.LogBound.TraceCharts.IssueFamily

/-!
# The length of the H instruction on the issued spread

Trmark 189–209 and trchoice 348–425. The price plan counts the full
tensor marking orders times the original calendar window count.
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

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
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

open MarkedSystems HodgeBounds PuiseuxBounds
open TraceCharts MarkedCharts LevelTorsors LegendreBlock Polynomial
open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily Transport
open JointPlan.Centres OperandLetters

variable {nᵣ N : ℕ} {Vᵣ : Universal (target f.π.toProjector) nᵣ}
  {Uᵣ : ScalarOpen Vᵣ.family} {Kᵣ L : Type} [Field Kᵣ] [Field L]
  [Algebra (MvPolynomial (Fin nᵣ) Uᵣ.C.R) Kᵣ] [Algebra Kᵣ L]
  {Bᵣ : TorusCharts.Centre Uᵣ N Kᵣ L} {J I Hᵣ : Type} {Dᵣ : Bᵣ.Paths J I Hᵣ}
  {σᵣ : k →+* ℂ} {sᵣ : Vᵣ.family.Normalized l.T}
  {ι : Type} {zᵣ : ι → l.T.R} {Cᵣ : Dᵣ.OnCover sᵣ zᵣ σᵣ}
  {Tᵣ : Type} [CommRing Tᵣ] {pᵣ : Bᵣ.ring[X] →+* Tᵣ} {qᵣ : Tᵣ →+* Bᵣ.ring}
  {Pᵣ : PuncturedLineData Bᵣ.ring} {Q : PuncturedLineData Tᵣ}
  [IsDomain Tᵣ] {A : Type} {Yᵣ : A → Tᵣ} (R : BlockModel Cᵣ pᵣ qᵣ Pᵣ Q Yᵣ)
  {Eᵣ : IntermediateField ℚ ℂ} [FiniteDimensional ℚ Eᵣ]
  {cᵣ : Eᵣ} {a : LegendreBlock.Pair cᵣ}

variable [Fintype J]
  {Λ₀ : Request (2 * f.π.a) d → g.Active → Type} [∀ ν y, Fintype (Λ₀ ν y)]
  (paths : ∀ ν y, Λ₀ ν y → Pass R.cage.W (chart cᵣ).U)
  (frames : ∀ ν y i, BlockFrames R.cage a (paths ν y i))
  (levels : ∀ ν y, Λ₀ ν y → ℕ) (five : Request (2 * f.π.a) d → g.Active → Five)
  (ξ : Cᵣ.P.Cover Bᵣ.ring →+* ℂ)
  [IsDomain Bᵣ.ring] [Nontrivial (Cᵣ.P.Cover Bᵣ.ring)]
  (delay : ℕ → ℕ) (lifts : ℕ+)
  (hlifts : (lifts : ℕ) = Module.finrank (Localization.Away Cᵣ.P.d) (Cᵣ.P.Cover Bᵣ.ring))

attribute [local instance] SpreadSheets.domain

local notation "issued" => PreparedPlan.FramesAt.table
  (SpreadFrames.generic (SpreadSheets.Family.spread (R.issueFamily paths frames levels five) ξ)) lifts

include hlifts in
set_option maxHeartbeats 400000 in
/-- The length equality for transporting a uniform program to its geometric grid. -/
theorem issuedCounts_sheetCount (n j : ℕ) (ν : Request (2 * f.π.a) d) (y : g.Active) :
    (g.issuedCounts P hi V ((issued).prescription.instructions delay)).len n j ν y =
      R.sheetCount (paths ν y) (frames ν y) (levels ν y) (((V y.1).raw j).window n : ℕ) := by
  have hk : 1 < (r.round.k i : ℝ) := one_lt_two.trans_le (P.two w.w)
  change (((issued).terms delay hk).marks j ν y : ℕ) * (((V y.1).raw j).window n : ℕ) = _
  exact R.issueSize paths frames levels five ξ ν y delay hk
    (((V y.1).raw j).window n : ℕ) lifts hlifts j

end PricePlan
end
end SectionConjecture.LogBound.TorusLevels
