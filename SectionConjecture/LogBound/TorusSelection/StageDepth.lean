/-
Unchecked draft for piece 12 of #5954. This file still lacks the preparation
clause at the actual booked seat. Retain AssignedPage.PreparedAt for that
seat and its scalar support, including the register shift, when defining
the ordinary record. BackedSeat is a dependency from draft #5778.
The text below is the original 29 December draft of the stage test.
-/

import SectionConjecture.LogBound.SeedEstimates.ScalarRegistration
import SectionConjecture.LogBound.TorusSelection.ScalarSupport
import SectionConjecture.LogBound.TorusSelection.RecordedDay
import SectionConjecture.LogBound.TorusSelection.BackedSeat
import SectionConjecture.LogBound.TorusSelection.ScheduledSeat

/-!
# Register the actual prices before the experiment

Trmark 189–220, trchoice 348–425, trcal 82–94. At each right ordinal
choose the same ticket for the algebraic comparison and the schedule
test. The four ordinary tests share a count and the normalized family
comes from a single instruction on the joint cover.
-/

set_option autoImplicit false

noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.M5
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
variable [Tangent.Current] {F₀ : ArchSlice.OccurrenceFormat} {w : ℕ}
variable {J ε : ℝ} {x : F₀.Entry ((w ^ 2 : ℕ) : ℝ) J ε}

/-- The two plans as issued. The sample on the first side precedes
the change to the representative of each occupied bin. -/
def IssueAtSeat.PlansReady (u : IssueAtSeat x) : Prop :=
  let page := u.recipe.page (u.band.preimage w)
    (fun l => LeafSeat.page (u.seats l) u.grade)
  Ready ((w ^ 2 : ℕ) : ℝ)
    (Moving.ofPage u.budget u.band w u.D page u.plan u.pattern u.probe u.t u.table.rows).m
    u.plan ∧ Ready ((w ^ 2 : ℕ) : ℝ) u.scalar.m u.scalar.p

omit [Tangent.Current] in
/-- The observed table and the re-read embedding have no effect on
the page input or the scalar sample. -/
theorem IssueAtSeat.PlansReady.read {u : IssueAtSeat x} (paid : u.PlansReady)
    {X X' : Type} [AddCommGroup X] [AddCommGroup X']
    {eM : X ≃+ (Band.regionWire (u.band.band w) u.D).X} {eA : X' ≃+ u.scalar.Y}
    {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ} {S : F₀.Y → ℝ}
    (rd : (u.prepared eM eA).Read ℓ σ S) :
    Ready ((w ^ 2 : ℕ) : ℝ) ((u.prepared eM eA).onTable rd.observed).m u.plan ∧
      Ready ((w ^ 2 : ℕ) : ℝ) rd.scalar.m rd.scalar.p :=
  paid

end SectionConjecture.LogBound.SeedEstimates.M5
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




attribute [local instance] SeedRules.finite
attribute [local instance] Tangent.Edge.current
open PreparedPlan PreparedPlan.DirectCommon
open OrdinaryReceipt

namespace OrdinaryReceipt

open PreparedPlan PreparedPlan.DirectCommon Filter
open PriceChange CatalogueLevels Construction ProductDisks PassiveWindows
open Schanuel Presentation CAT Circuit Seating Arena SeedCompilation
open TorusExpansion.Interpolation

variable {q : WorkingAt z} {v : BudgetAt z}
    (menu : PriceMenu q) (floor : menu.scalar.Z → ℝ) (probe : ℕ)
    (ξc : r.P.Cover Bᵣ.ring →+* ℂ) (lifts : ℕ+)
    (m₀ : ModelCert r C Ls F Menus (SeedFrames.bottomProduct F.frames 1).val q)

attribute [local instance] JointPlan.Centres.fibreFintype
attribute [local instance] JointPlan.Centres.LiftPairing.fibreNonempty

open SeedLines

variable (T : ScheduleTemplates)

section
variable
    {c : PriceCert v (SourceTerms.of_frames z menu.frames 6) menu.scalar}
    (d : PriceInputs q c) (fund : menu.Funded floor probe d)
    {j i : ℕ} {b : PreparedPlan a.r q.E z.B q.t (q.w j) v.regime}
    {hi : b.plan.threshold ≤ i}
    {P : Packet a.r q.E q.D z.B (OrdinaryLevels.refineOpens q.Xp q.Hl (q.U₀ j)).W
      q.t i (q.w j).w.q}
    (Ce : ∀ l : P.Label, MarkedCentres.Centre P l q.Hl)
    (pts : SeedPoints Ls m₀.site.patch m₀.site.right m₀.site.Y a.r P Ce m₀.site.R₀'
      m₀.site.ε m₀.site.δ' F.frames (fun _ => 1) (fun _ => le_rfl)
      (SeedFrames.bottomProduct F.frames 1).val)
    (dc : b.DirectCommon (SpreadSheets.Base (r.P.fromSpread Bᵣ.ring)) lifts i hi P a.d) (w : ℕ)
    (pack : dc.CompositePacket (compositeSeeds Ls F d) ((w ^ 2 : ℕ) : ℝ)
      c.quote.reservation.J (ProductDisks.Book.accuracy
        (PassiveWindows.allowance (z.δ / 100)
          (JointPlan.Frame.sourceCap u.shape u.band.width a.r.window.lambda₀ z.t₀) / 4 / 2)
        (5 * Request.count (2 * f.π.a) a.d)))

local notation "levels₀" => (fun _ : ϑ => d.top i)
set_option quotPrecheck false in
local notation "order₀" => (Ls.family F.frames).orderUpTo (d.top i)
local notation "dvd₀" =>
  Ls.dvd_orderUpTo F.frames levels₀ (top := d.top i) (fun _ => le_rfl)

set_option quotPrecheck false in
local notation "rightOrder" ν:max y:max lab:max =>
  HReading.marksRight (pl := b) (hi := hi) (rq := ν) (alt := y) m₀ d ξc Ce pts lab

set_option quotPrecheck false in
local notation "menuEntry" ν:max y:max τ:max =>
  (d.books j).entry ν (d.pick j b.plan i hi P ν y) τ

set_option maxHeartbeats 400000 in
/-- Each right ordinal has one seat and one booking on the recorded
entry. Its bin uses the prescribed instruction and the price belongs
to this seat's test. -/
def Appointments (shift : Ls.TicketShift F.frames levels₀ order₀ dvd₀) : Prop :=
  ∀ ν y (lab : P.Label),
    let ord := rightOrder ν y lab
    ∃ h : (dc.table.marks 0 ν y : ℕ) = ord.marks,
    ∀ τ (hτ : τ ≠ LogBound.Test.H),
      let height := Flags.Amplitude.dyadic y.1.val.val.2.2
      (pack.entries.reading ν y τ hτ lab).route.AtDepths
        height v.regime.C y.1.exponent (order₀) (b.plan.params i P).ordinary ∧
      ∀ l₁ : Fin (dc.table.marks 0 ν y),
      let entry := menuEntry ν y τ
      let bill := c.bills.input entry.index
      ∃ s : Ls.OrderedSeat F.frames levels₀ order₀ dvd₀
        ((Ce lab).ext.toQ.comp (ord.marked (Fin.cast h l₁)).2.toRingHom)
        menu.frames c.quote.reservation (d.pick j b.plan i hi P ν y).1.1
        (fund.large _) fund.holeBound (pack.entries.registered ν y τ hτ lab l₁),
        s.MarkedBy shift ∧ s.assigned.issue.PlansReady ∧
        c.bills.Registered (d.pick j b.plan i hi P ν y).1.2 s.assigned.issue.scalar
          height v.regime.C y.1.exponent d.limits.D menu.list.jets menu.depth ∧
        ∃ booking : s.Booking T j (entry.plan.design entry.pick).pair.letters,
        booking.scalar.supported ∧ 1 ≤ T.terminal j booking.test ∧
        10 * gateAllowance bill.moving + 5 * gateAllowance bill.scalar +
          T.terminal j booking.test ≤ b.plan.env.F


end

set_option maxHeartbeats 400000 in
/-- Keep the very seats, issued table, chart, plan and booking at the
right ordinals. On admitted inputs the changes on all occupied bins
come from the fixed reference chosen before this packet. The application
takes `valid` to be stage admission and `refs` to be the stage references.
The admitted input is recovered at the original certificate when the
ordinary record is opened. -/
def stageTest
    (valid : ∀ {c : PriceCert v (SourceTerms.of_frames z menu.frames 6) menu.scalar},
      PriceInputs q c → Prop)
    (refs : ∀ {c : PriceCert v (SourceTerms.of_frames z menu.frames 6) menu.scalar}
      (d : PriceInputs q c), valid d → HReading.References m₀ d) :
    PhysicalTest menu floor probe lifts m₀ v :=
  fun {_} d fund {j i _ _ _} Ce pts dc w pack =>
    ∃ shift, Appointments menu floor probe ξc lifts m₀ T d fund Ce pts dc w pack shift ∧
      ∀ h : valid d, ∃ (late : (refs d h).start j ≤ i) (ready : m₀.site.Ready q j i),
        shift = ((refs d h).reference j i late ready).fixedInstruction.rule.shift

end OrdinaryReceipt
end Coverage
end
end SectionConjecture.LogBound.TorusSelection
