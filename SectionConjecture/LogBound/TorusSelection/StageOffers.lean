import SectionConjecture.LogBound.TorusSelection.StageAtEntry
import SectionConjecture.LogBound.TorusSelection.StageChoices
import SectionConjecture.LogBound.TorusSelection.InvoicePayment

/-!
# The offers of the H banks on the registered reference

The stage and its original embedding are fixed. Choose one book before
replicas and use it both for the geometric registration and the trial.
Use the original invoice for payment on the selected page.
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



variable (lifts : ℕ+) (origin : PageOrigin (F := F) ins columns)
  (atEntry : EntryTest m₀ ins columns ξc)

set_option quotPrecheck false in
local notation "entry₁" => fromEntry m₀ ins columns ξc atEntry
set_option quotPrecheck false in
local notation "book₁" => selectedBook m₀ ins columns ξc refs origin entry₁

set_option maxHeartbeats 400000 in
/-- The producer supplies an assigned pair with its replay stamp and
the prices for replaying that same selection. -/
def EntryOffers : Prop :=
  (∀ j, ∀ᶠ i in atTop, CanIssue m₀ ins columns ξc refs origin entry₁ j i) ∧
  ∀ j, ∀ᶠ i in atTop, ReplayPrices m₀ ins columns ξc refs lifts
    (installedReplay m₀ ins columns ξc refs book₁)
    (issuedPieces m₀ ins columns ξc entry₁ book₁) j i

set_option maxHeartbeats 400000 in
/-- The chosen stamp witnesses admission on precisely the page used for
the payment. No additional choice of lists is made for the invoice. -/
theorem offers_at_entry
    (hlifts : (lifts : ℕ) = Module.finrank (Localization.Away r.P.d) (r.P.Cover Bᵣ.ring))
    (h : EntryOffers m₀ ins columns ξc refs lifts origin atEntry) :
    ∀ j, ∀ᶠ i in atTop, OffersAt m₀ ins ξc refs lifts
      (atStage m₀ ins columns ξc refs origin atEntry) j i := by
  refine book_offers m₀ ins columns ξc refs lifts origin entry₁ book₁ hlifts ?_ h.2 ?_
  · intro j
    exact (h.1 j).mono fun _ hi =>
      selected_admitted m₀ ins columns ξc refs origin entry₁ hi
  · intro j
    exact Eventually.of_forall fun i =>
      invoice_payment m₀ ins ξc refs lifts (bookPage m₀ ins columns ξc refs origin book₁) j i

end HReading
end Coverage
end
end SectionConjecture.LogBound.TorusSelection

namespace SectionConjecture.LogBound.TorusSelection.Coverage

open SAV AV Vertical TorusCharts TorusCharts.Centre MarkedCharts MvPolynomial GenericData
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds
open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open SeedEstimates.CircleSeed.GeometricTree

attribute [local instance] Counterexample.Coordinates.completedAlgebra

noncomputable section

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {X : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {c₀ : Counterexample G X m y} {c : c₀.Coordinates} {o : c₀.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {l : o.Charts f.π.toProjector}
  {U : ScalarOpen l.φ.W.family}
  {K : Type} [Field K]
  [Algebra (MvPolynomial (Fin f.π.a) U.C.R) K]
  {σ : k →+* ℂ}

variable [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] [CharZero K]
  [IsFractionRing (MvPolynomial (Fin f.π.a) U.C.R) K]
  [Tangent.Current] {Kd : IntermediateField ℚ ℂ}
  [Algebra K ℂ] {D : Desk Kd} {Nd : Ordinary.Generators (SeedBridge.initialDesk D)}
  {Bt : Ordinary.Tests Nd} {e : Setup l} {ε : ℝ}

open SeedBridge SeedEstimates.CircleSeed.GeometricTree.Ordinary PeriodFlags

set_option quotPrecheck false in
local notation "h₀" => f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim

variable {src : MarkedSource D h₀}


open OAI.NumberTheory.Transcendence.Groups JointPlan.Centres
open Ordinary.Requests

attribute [local instance] Clarity.holds
open SeedCategory FormalFlags FlagInterpolation KummerPanel PlaneAnchor

variable {closed : src.Closed} {a : StageAt e} {n : Fin h₀}


namespace StageOrder

attribute [local instance] SeedInput.seedFintype SeedInput.endFintype SeedInput.pathFintype
attribute [local instance] Classical.propDecidable

open TraceCharts SeedEstimates PricePlan OperandLetters PriceChange TourFormats.ScalarBills
open CatalogueLevels.PhysicalLayer CostedLists
open TorusLevels

variable (w : StageOrder (U := U) (K := K) σ ε Bt src closed a n)
  {r : w.toPlan.input.joint.OnCover l.sectionAtZero (fun g : e.Y => g.val) σ}
  (R : w.toPlan.systems.Realization r)
  [Nontrivial (r.P.Cover w.toPlan.B.ring)]
  [Nonempty w.toPlan.input.Seed]
  [Module.Finite (Localization.Away r.P.d) (r.P.Cover w.toPlan.B.ring)]
  [Module.Free (Localization.Away r.P.d) (r.P.Cover w.toPlan.B.ring)]
  [IsDomain w.toPlan.B.ring] [Algebra.Etale (Localization.Away r.P.d) (r.P.Cover w.toPlan.B.ring)]
  [NumberField f.π.F] [Algebra f.π.F ℂ]
  {C : ArcChart l (fun g : e.Y => g.val)}
  (u₀ : Sol r.P.zeroPoint (r.P.Cover w.toPlan.B.ring))

open HReading TorusLevels JointPlan.Centres MarkedDraws
attribute [local instance] TraceCharts.SpreadSheets.domain
attribute [local instance] ListTerms.finite ListTerms.tails PacketRates.finite

set_option quotPrecheck false in
local notation "C₁" => (SeedFrames.bottomProduct R.family.frames 1).val
set_option quotPrecheck false in
local notation "menus₁" => seedMenus R.lines R.family (SeedFrames.bottomProduct R.family.frames 1).val
set_option quotPrecheck false in
local notation "ξ₁" => σ.comp u₀.toRingHom


variable {menu : MenuChoice (r := r) (C := C) (R := R)}
    {floor : FloorChoice (r := r) (C := C) (R := R) menu}
    {probe : ProbeChoice (r := r) (C := C) (R := R)}
    (refs : RefChoice a menu floor probe)
    (templates : ScheduleTemplates)

set_option maxHeartbeats 400000 in
/-- Use the same schedule that was fixed for the menu, with a single
booking on the original labels before replay. -/
def issuedPages : PageChoice a menu floor probe ξ₁ refs := by
  intro a' u z q v m st tf cert ins valid
  exact w.scheduledPageTest R u₀ m ins valid.1 (refs m ins valid) templates

set_option maxHeartbeats 400000 in
/-- At the given stage supply admission and replay prices for the selected pair.
Admission supplies the equality of stages before the origin is used. -/
theorem stage_offers (lifts : ℕ+)
    (hlifts : (lifts : ℕ) = Module.finrank (Localization.Away r.P.d)
      (r.P.Cover w.toPlan.B.ring))
    (make : ∀ {u : RegisterAt a} {z : LocalAt u} {q : WorkingAt z} {v : BudgetAt z}
      (m : ModelCert r C R.lines R.family menus₁ C₁ q)
      {st : SourceTerms} {tf : ScalarFormats} {cert : PriceCert v st tf}
      (ins : PriceInputs q cert) (valid : StageAdmitted a menu floor probe m ins),
      EntryOffers m ins w.toPlan.cH ξ₁ (refs m ins valid) lifts (w.origin R ins)
        (scheduledEntry m ins w.toPlan.cH ξ₁ templates)) :
    OffersChoice a menu floor probe ξ₁ lifts refs (w.issuedPages R u₀ refs templates) := by
  intro a' u z q v m st tf cert ins valid
  have same : a' = a := valid.1
  subst a'
  exact offers_at_entry m ins w.toPlan.cH ξ₁ (refs m ins valid) lifts (w.origin R ins)
    (scheduledEntry m ins w.toPlan.cH ξ₁ templates) hlifts (make m ins valid)

end StageOrder
end
end SectionConjecture.LogBound.TorusSelection.Coverage
