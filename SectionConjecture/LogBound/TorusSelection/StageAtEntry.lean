import SectionConjecture.LogBound.TorusSelection.ScheduledEntry
import SectionConjecture.LogBound.TorusSelection.StageAddress

/-! # The page and the trial at the admitted stage of the register -/

set_option autoImplicit false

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

open TraceCharts SeedEstimates PricePlan OperandLetters PriceChange TourFormats.ScalarBills
open CatalogueLevels.PhysicalLayer CostedLists

variable (w : StageOrder (U := U) (K := K) σ ε Bt src closed a n)
  {r : w.toPlan.input.joint.OnCover l.sectionAtZero (fun g : e.Y => g.val) σ}
  (R : w.toPlan.systems.Realization r)
  [Fintype w.toPlan.input.Seed]
  [∀ t, Fintype (Routes.Vertex (w.toPlan.input.E t) (w.toPlan.input.A t)
    (w.toPlan.input.depth t))]
  [∀ t, DecidableEq (Routes.Vertex (w.toPlan.input.E t) (w.toPlan.input.A t)
    (w.toPlan.input.depth t))]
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

variable {a' : StageAt e} {u : RegisterAt a'} {z : LocalAt u} {q : WorkingAt z}
  {v : BudgetAt z} {st : SourceTerms} {tf : ScalarFormats} {cert : PriceCert v st tf}
  (m₀ : ModelCert r C R.lines R.family menus₁ C₁ q) (ins : PriceInputs q cert)

set_option maxHeartbeats 400000 in
/-- Substitute the stage component of admission before using the
display of this marked source. Install the arithmetic trial at the
entry identified on this same display. -/
def stagePageTest (same : a' = a) (refs : References m₀ ins)
    (atEntry : EntryTest m₀ ins w.toPlan.cH ξ₁) : PageTest m₀ ins ξ₁ refs := by
  subst a'
  exact atStage m₀ ins w.toPlan.cH ξ₁ refs (w.origin R ins) atEntry

set_option maxHeartbeats 400000 in
/-- Use the templates chosen for the stage menu. The book lookup at this
packet retains the two reserved bills, the supporting scalar charts and
the scheduled test at every original ordinal. -/
def scheduledPageTest (same : a' = a) (refs : References m₀ ins)
    (templates : ScheduleTemplates) : PageTest m₀ ins ξ₁ refs :=
  w.stagePageTest R u₀ m₀ ins same refs
    (scheduledEntry m₀ ins w.toPlan.cH ξ₁ templates)

end StageOrder
end
end SectionConjecture.LogBound.TorusSelection.Coverage
