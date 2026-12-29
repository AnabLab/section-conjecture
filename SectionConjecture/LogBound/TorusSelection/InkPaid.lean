import SectionConjecture.LogBound.TorusSelection.PhysicalList
import SectionConjecture.LogBound.PriceChange.MovingEntries
import SectionConjecture.LogBound.PriceChange.ReservedJobs

/-!
# Fees retained on the two original H preparations

Trchoice 34–107, 371–425 and trcal 194–258. These conditions are fixed
on the actual programs at issue, before measuring the two lists.
-/
set_option autoImplicit false


namespace SectionConjecture.LogBound.TorusSelection

noncomputable section

open SAV IntermediateField Filter Topology
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV Marking AffinePackets Fibres SmallDivision
open Counterexample.Coordinates.Prepared

attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra.IsAlgebraic ℚ k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {l : o.Charts f.π.toProjector}

open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open Counterexample.Original.Charts
open AV.Local Vertical.Coefficients RowAssembly
open Counterexample Counterexample.Coordinates
open MarkedSelection TorusCharts MarkedTransfer Vertical Division

namespace Coverage

open TorusLevels OAI.NumberTheory.Transcendence.Groups
open scoped Classical

variable {e : Setup l}

variable {a : StageAt e} {u : RegisterAt a}

open TorusExpansion TorusSamples
open OAI.NumberTheory.Transcendence.Arith
open Marking AGp.Mark JointPlan PeriodBoxes Sampling
open TraceCharts
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open Polynomial MarkedCentres
open TorusCharts MarkedCharts LevelTorsors LegendreBlock
open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily Transport
open LocalSplitting Receiver Receiver.Pullback
attribute [local instance] PairPatch.ring PairPatch.alg
variable {nᵣ Nᵣ : ℕ} {Vᵣ : Universal (Projection.Geometry.target f.π.toProjector) nᵣ}
  {Uᵣ : ScalarOpen Vᵣ.family}
  {Kᵣ Lᵣ : Type} [Field Kᵣ] [Field Lᵣ] [Algebra (MvPolynomial (Fin nᵣ) Uᵣ.C.R) Kᵣ]
  [Algebra Kᵣ Lᵣ] {Bᵣ : TorusCharts.Centre Uᵣ Nᵣ Kᵣ Lᵣ}
  {ϑ : Type} {Jᵣ Iᵣ Hᵣ : ϑ → Type} {Dᵣ : ∀ t, Bᵣ.Paths (Jᵣ t) (Iᵣ t) (Hᵣ t)}
  {σᵣ : k →+* ℂ} {sᵣ : Vᵣ.family.Normalized l.T} {ιᵣ : Type} {zᵣ : ιᵣ → l.T.R}

variable {Λ : Type}
open MarkedDraws AffinePackets.Graph.Extensions TorusExpansion.Interpolation
attribute [local instance] Packet.ground Packet.tower

variable [NumberField f.π.F] [Algebra f.π.F ℂ] {z : LocalAt u}
  {r : (Centre.Paths.jointPaths Dᵣ).OnCover sᵣ zᵣ σᵣ} {C : ArcChart l (fun g : e.Y => g.val)}
  {Ls : SeedLines r} {F : Ls.Frames Λ} {Menus : SeedMenus (e := e) r}
  [Fintype ϑ] [Nonempty ϑ] [∀ t, Fintype (Jᵣ t)] [∀ t, DecidableEq (Jᵣ t)]
  [Module.Finite (Localization.Away r.P.d) (r.P.Cover Bᵣ.ring)]
  [Module.Free (Localization.Away r.P.d) (r.P.Cover Bᵣ.ring)] [Nontrivial (r.P.Cover Bᵣ.ring)]
  [IsDomain Bᵣ.ring] [Algebra.Etale (Localization.Away r.P.d) (r.P.Cover Bᵣ.ring)]

attribute [local instance] TraceCharts.SpreadSheets.domain
open SeedEstimates PricePlan OperandLetters PriceChange TourFormats.ScalarBills
open CatalogueLevels.PhysicalLayer JointPlan.Centres MarkedDraws CostedLists

attribute [local instance] ListTerms.finite ListTerms.tails PacketRates.finite


open PreparedPlan PreparedPlan.DirectCommon

open TorusExpansion.Interpolation PriceChange.RoleSlots SeedLines SeedLines.AtOrder
open MovingGates SeedEstimates.ArchSlice VolumeComparison Puiseux
open HodgeBounds.FourierGates
attribute [local instance] JointPlan.Centres.fibreFintype
attribute [local instance] JointPlan.Centres.LiftPairing.fibreNonempty

namespace HReading

open InternalSheets Schanuel Presentation Circuit HodgeBounds.DiagramBounds
open Seating Arena SeedCompilation Adapter Construction Schanuel.ThermalPrice
open scoped Grid Alphabet

namespace PhysicalIssue

variable {labels : Type} {marks : labels → ℕ}
    {Δ : Type} [Fintype Δ] {o₁ d r₀ : ℕ} {exponent charge κ : ℝ}
    {level : ℕ} {frames : ∀ t, MarkedCharts.SeedFrames (Ls.line t).cage.W}
    (bill : PhysicalIssue labels marks Δ o₁ d r₀ exponent charge κ level Ls frames)

attribute [local instance] PhysicalIssue.finiteB PhysicalIssue.finiteI

/-- A common moving rate over the issued sources and a scalar cutback
bound at the actual amplitude. The same two bounds pay both orders. -/
def InkPaid : Prop :=
  (∃ G : ℝ, 0 ≤ G ∧ Wire.charge G bill.η ≤ 1 ∧
    ∀ z, ((30 * (bill.sources z).l * ((bill.sources z).jets + 1) : ℕ) : ℝ) *
      bill.axes.dep.Sm.val ≤ G * κ) ∧
  ∃ M : ℕ, ModeEstimates.Fit κ bill.η' bill.scalar.ℓ.S M ∧
    bill.scalar.P.cutback bill.scalar.d ≤ M ∧ MarkedMesh.charge M bill.η' ≤ 1

/-- Both prescriptions of the selected entry pay their own program.
The scalar plan is ready before any measurement. For the moving one
the corresponding assertion is already part of the issue limits. -/
def ReservedBills (moving scalar : HodgeBounds.Recipe) (left right : ℝ) : Prop :=
  bill.moving.budget.invoice.recipe = moving ∧ bill.moving.budget.invoice.budget ≤ left ∧
  bill.scalar.budget.invoice.recipe = scalar ∧ bill.scalar.budget.invoice.budget ≤ right ∧
  Ready κ bill.scalar.m bill.scalar.p

end PhysicalIssue
end HReading
end Coverage
end
end SectionConjecture.LogBound.TorusSelection
