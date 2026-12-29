import SectionConjecture.LogBound.SeedEstimates.ScalarRegistration
import SectionConjecture.LogBound.TorusSelection.AtEntry
import SectionConjecture.LogBound.TorusSelection.InkPaid
import SectionConjecture.LogBound.TorusSelection.ScalarSupport

/-!
# Schedule witnesses for the original H issue

Use one template for each unlabelled scalar route and one test at
each original arc ordinal. Read all the terminal units of a later
replica from the same marked table by the inverse order on the receipt.
-/

set_option autoImplicit false

noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates
open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter
open Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice DigitWindows LimitStates
open Construction BoundaryCosts Schanuel.ThermalPrice HodgeState Transport.PeriodCalibration
open CircleSeed OrdinaryTree LeafSeat MarkedWires Grid Groups JointPlan.DiskCentre
open Nonstandard Matrix MarkedCharts MovingGates MumfordTate.Spec ArchSlice Wire.Letters
open RootedSweep PassiveWindows ProductDisks TourFormats
open scoped Grid Alphabet UpperHalfPlane
open Arith

variable {k η J ε : ℝ}

variable {v : TourFormats} {h d : ℕ} {b : Scales.Band} {δ Bc L : ℝ}
    {hδ : 0 < δ} {hB : 0 ≤ Bc} {s : ScalarFormats}
    {R : v.Reservation h d b hδ hB L} (inv : TourFormats.ScalarBills R s)

local notation "acc₁" => Book.accuracy (PassiveWindows.allowance (δ / 100) Bc / 4 / 2)
  (5 * Request.count h d)


/-- The issued scalar program has the booked format. The chosen pool
and the depth of the program determine which numerical upper bounds
can be supplied by the price menu. -/
def TourFormats.ScalarBills.IssuedProgram (z : s.Z) (v₀ : Program k η J ε)
    (height C power limit : ℝ) : Prop :=
  J = R.J ∧ ε = (acc₁) ∧ ∃ x : Program k η R.J (acc₁), HEq v₀ x ∧
    ∀ jets depth : ℕ, v₀.P.tax ≤ 10 * (jets + 1) → v₀.d ≤ depth →
      inv.Registered z x height C power limit jets depth

end SectionConjecture.LogBound.SeedEstimates
end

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


variable {st : SourceTerms} {tf : ScalarFormats} {q : WorkingAt z}
    {v : BudgetAt z} {cert : PriceCert v st tf}
    (m₀ : ModelCert r C Ls F Menus (SeedFrames.bottomProduct F.frames 1).val q)
    (ins : PriceInputs q cert)

open PreparedPlan PreparedPlan.DirectCommon

open TorusExpansion.Interpolation PriceChange.RoleSlots SeedLines SeedLines.AtOrder
open MovingGates SeedEstimates.ArchSlice VolumeComparison Puiseux
open HodgeBounds.FourierGates
attribute [local instance] JointPlan.Centres.fibreFintype
attribute [local instance] JointPlan.Centres.LiftPairing.fibreNonempty

namespace HReading

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open FormalFlags MarkedSystems
open SeedEstimates.CircleSeed.GeometricTree
open SeedEstimates.CircleSeed.GeometricTree.Ordinary
open SeedEstimates.CircleSeed.GeometricTree.Ordinary.DisplayColumns
open Schanuel Presentation
open OAI.Analysis.Harmonic
open scoped Alphabet Grid
attribute [local instance] beltGateSky Clarity.holds

variable [Tangent.Current] {Kd : IntermediateField ℚ ℂ} {Pd : Desk Kd → Prop}
    {d₀ E : Subtype Pd} {Ng : Generators d₀} {Bt : Tests Ng}
    {live : LivePlan (admissible d₀ Bt.selection) E} {height degree rank : ℕ}
    {flag : ModuleFlag Kd (PeriodFlags.Ix height degree rank)}
    {panel : Panel 2 E.1 (PeriodFlags.Ix height degree rank)}
    {central : CentralPlan (admissible d₀ Bt.selection) E panel flag live}
    (columns : DisplayColumns central) (ξc : r.P.Cover Bᵣ.ring →+* ℂ)
    (refs : References m₀ ins)

variable {j : ℕ} {pl : PreparedPlan a.r q.E z.B q.t (q.w j) v.regime}
    {i : ℕ} {hi : pl.plan.threshold ≤ i}
    {P : Packet a.r q.E q.D z.B (OrdinaryLevels.refineOpens q.Xp q.Hl (q.U₀ j)).W
      q.t i (q.w j).w.q}
    (Ce : ∀ l : P.Label, MarkedCentres.Centre P l q.Hl)
    (pts : SeedPoints Ls m₀.site.patch m₀.site.right m₀.site.Y a.r P Ce m₀.site.R₀'
      m₀.site.ε m₀.site.δ' F.frames (fun _ => 1) (fun _ => le_rfl)
      (SeedFrames.bottomProduct F.frames 1).val)
    {rq : Request (2 * f.π.a) a.d} {alt : pl.plan.Active}


open OperandCosts OperandSheets JointPlan Schanuel.ThermalPrice CostedLists
open PlacementMean RowLaws SignedSamples BoundaryCosts.Physical
open CAT Window HodgeBounds.DiagramBounds ShiftedLattice
open InternalSheets Circuit HodgeBounds.DiagramBounds
open Seating Arena SeedCompilation Adapter Construction Schanuel.ThermalPrice
open PeriodBounds Groups FullRows ScalarSteps TerminalBudget
open PadicSchanuel FourierFrames Polylogarithm TorusActions TorusCovariance
open Pitch.Stock SurfaceEnergy.JetCost Flags FinitePanels Schanuel.Pairing
open LeafLinks LeafPlacement LeafTemplates LeafGates ArchOutput
open scoped Alphabet

attribute [local instance] PhysicalIssue.finiteB PhysicalIssue.finiteI
  ArcList.vars ArcList.field ArcList.number Run.fin Run.dec

section

variable {m₀ ins columns ξc Ce pts}
  (pr : IssuePair m₀ ins columns ξc (pl := pl) (hi := hi) Ce pts (rq := rq) (alt := alt))

set_option quotPrecheck false in
local notation "ordA" lab:max => marksLeft (pl := pl) (hi := hi) (rq := rq) (alt := alt)
  m₀ ins ξc Ce pts lab
set_option quotPrecheck false in
local notation "orders₁" => (pl.plan.modes P hi).orders


open Coding.SmallColumns.Table TorusLevels.PreparedPlan.DirectCommon.IssuedBelts


open Scales

variable {pr} (basis : pr.ReplayBasis)


open PeriodBounds.ExactCosts TourFormats.ScalarBills
open SeedEstimates SeedEstimates.ArchSlice

variable (S : ScheduleTemplates)
set_option quotPrecheck false in
local notation "menu₁" =>
  (ins.books j).entry rq (ins.pick j pl.plan i hi P rq alt) .H

set_option genInjectivity false in
set_option genSizeOfSpec false in
set_option maxHeartbeats 400000 in
/-- A booking on the original H issue. Each test belongs to a label
and its original mark. Its fee index is fixed before the cloud. The
subsequent gate estimates use this same index at the measured mark. -/
structure IssuePair.ReplayBasis.Booking where
  movingForm : pr.pair.moving.prep.anc.form = (cert.bills.input (menu₁).index).left
  scalarForm : pr.pair.scalar.prep.anc.form = (cert.bills.input (menu₁).index).right
  width : pr.pair.J = cert.quote.reservation.J
  probes : pr.pair.moving.t ≤ 0 ∧ pr.pair.scalar.t ≤ 0
  ink : pr.pair.toPhysicalIssue.InkPaid
  reserved : pr.pair.toPhysicalIssue.ReservedBills
    (cert.bills.recipes (.inl (menu₁).index.1)) (cert.bills.recipes (.inr (menu₁).index.2))
    (cert.bills.fees (.inl (menu₁).index.1)) (cert.bills.fees (.inr (menu₁).index.2))
  stops : S.Sources pr.pair.scalar
  support : stops.Support
  /-- Compare the program at the very scalar tag selected for the H entry. -/
  issued : cert.bills.IssuedProgram (menu₁).index.2 pr.pair.scalar
    (Flags.Amplitude.dyadic alt.1.val.val.2.2) v.regime.C alt.1.exponent ins.limits.D
  frame : pr.pair.scalar.ℓ.S false = v.regime.C * (a.r.round.k i : ℝ)
  order : ∀ z, pr.pair.scalar.P.e = (stops.source z).route.M.e
  converges : ∀ σ W, pr.pair.scalar.P.Aired σ W → ∀ z,
    SeedEstimates.MarkedPath.Converges (SeedEstimates.CuspPath.paths (stops.paths z)) σ W
  source : pr.pair.B × Fin pr.pair.moving.N → S.Moving
  visits : ∀ x, (pr.pair.sources x).l ≤ S.length (source x) ∧
    (pr.pair.sources x).jets ≤ S.jets (source x) ∧ 1 ≤ S.level (source x)
  test : ∀ lab : P.Label, Fin (ordA lab).marks → S.Test j
  room : ∀ lab h,
    let entry := menu₁
    let selected := test lab h
    let bill := cert.bills.input entry.index
    (entry.plan.design entry.pick).pair.letters ≤ S.letters j selected ∧
    1 ≤ S.terminal j selected ∧
    10 * gateAllowance bill.moving + 5 * gateAllowance bill.scalar +
      S.terminal j selected ≤ pl.plan.env.F
  band : ∀ lab h, (basis.arc lab h).B = a.r.window.toBand

end

variable (S : ScheduleTemplates)

set_option maxHeartbeats 400000 in
/-- Select the data before replay. The basis contains the table,
marking, action and power series at every original arc position.
Its stamp is checked by the receipt at exactly that position. -/
def scheduledEntry : EntryTest m₀ ins columns ξc :=
  fun {_ _ _ _ _ _ _ _ _} _ basis => Nonempty (basis.Booking S)

variable (origin : PageOrigin (F := F) ins columns)

set_option maxHeartbeats 400000 in
/-- A book lookup fixes one basis and booking for all its marks.
In particular a subsequent gate comparison uses the test of its
original ordinal, including the same reset and replay action. -/
theorem recover_booking
    (pr : IssuePair m₀ ins columns ξc (pl := pl) (hi := hi) Ce pts (rq := rq) (alt := alt))
    (stamp : pr.ReplayStamp)
    (read : selectedBook m₀ ins columns ξc refs origin
      (fromEntry m₀ ins columns ξc (scheduledEntry m₀ ins columns ξc S))
      (hi := hi) Ce pts rq alt = some ⟨pr, stamp⟩) :
    ∃ basis : pr.ReplayBasis, Nonempty (basis.Booking S) ∧ basis.hasPrototype ∧
      stamp = basis.stamp ∧
      ∃ length jets, pr.Limits length jets ∧
        pr.geometryWith basis.extra basis.terms length jets := by
  have inputs := (selected_spec m₀ ins columns ξc refs origin
    (fromEntry m₀ ins columns ξc (scheduledEntry m₀ ins columns ξc S)) read).2
  obtain ⟨_, _, _, _, _, _, _, _, _, length, jets, limits, extra, terms, fit,
    same, basis, book, prototype, recorded, _, eq⟩ := inputs
  refine ⟨basis, book, prototype, recorded, length, jets, limits, ?_⟩
  have h : basis.extra = extra := (congrArg IssuePair.ReplayStamp.extra recorded.symm).trans same
  rw [h, eq]
  exact fit

end HReading
end Coverage
end
end SectionConjecture.LogBound.TorusSelection
