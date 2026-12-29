import SectionConjecture.LogBound.TorusSelection.GuardedPrice
import SectionConjecture.LogBound.TorusSelection.StageReferencesCalibrated
import SectionConjecture.LogBound.TorusSelection.StageTest
import SectionConjecture.LogBound.TorusSelection.StageAtEntry
import SectionConjecture.LogBound.TorusSelection.StagePrices

/-!
# Two guarded measurements on the admitted register

All references are at the same chosen lift and calibration. Fix the
book at stage admission. Carry the physical orders of this book at
their own level into the experiment before choosing the receiver.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusSelection.Coverage

open SAV AV Vertical TorusCharts TorusCharts.Centre
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open TorusLevels OAI.NumberTheory.Transcendence.Groups JointPlan.Centres
open TraceCharts MarkedCharts TorusExpansion

attribute [local instance] Counterexample.Coordinates.completedAlgebra

noncomputable section

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra.IsAlgebraic ℚ k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {X : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {c₀ : Counterexample G X m y} {c : c₀.Coordinates} {o : c₀.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {l : o.Charts f.π.toProjector}
  {U : ScalarOpen l.φ.W.family} {e : Setup l}
  {N : ℕ} {K L' : Type} [Field K] [Field L']
  [Algebra (MvPolynomial (Fin f.π.a) U.C.R) K] [Algebra K L']
  {B : Centre U N K L'} {ε : ℝ}


attribute [local instance] SeedInput.seedFintype SeedInput.endFintype SeedInput.pathFintype
attribute [local instance] Classical.propDecidable

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open FormalFlags Transport Matrix AlgebraicGeometry EtalePathAction
open SeedEstimates.CircleSeed.GeometricTree SeedEstimates.CircleSeed.GeometricTree.Ordinary
open SeedBridge AbelianPanel Filter

attribute [local instance] Clarity.holds
variable [Tangent.Current] [CharZero K] [IsFractionRing (MvPolynomial (Fin f.π.a) U.C.R) K]
    [Algebra K ℂ]
variable {L : Type} [Field L] [CharZero L] [Algebra k L]
    [Algebra L ℂ] [Algebra k ℂ] [IsScalarTower k L ℂ]
    [Algebra (MvPolynomial (Fin f.π.a) U.C.R) L]
    [IsScalarTower k (MvPolynomial (Fin f.π.a) U.C.R) L]
    [Algebra.IsAlgebraic (MvPolynomial (Fin f.π.a) U.C.R) L]
    [Algebra k K] [Algebra K L]
    [overK : IsScalarTower K L ℂ] [algK : Algebra.IsAlgebraic K L]
    [constK : IsScalarTower k K ℂ]
    [chartK : IsScalarTower k (MvPolynomial (Fin f.π.a) U.C.R) K]
    [chartL : IsScalarTower (MvPolynomial (Fin f.π.a) U.C.R) K L]
    {hh : U.h ≠ 0}
    {hinj : Function.Injective (algebraMap (MvPolynomial (Fin f.π.a) U.C.R) L)}
    {A : SectorInputs U hh hinj}

    {a : StageAt e}
    {n : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim)}
    (O : MarkedOrigin A)
    (w : StageOrder (U := U) (K := K) (algebraMap k ℂ) ε O.tests O.source O.closed a n)


set_option quotPrecheck false in
local notation "pl₀" => w.toPlan

variable {r : (pl₀).input.joint.OnCover l.sectionAtZero (fun g : e.Y => g.val) (algebraMap k ℂ)}
    {C : ArcChart l (fun g : e.Y => g.val)} {R : (pl₀).systems.Realization r}
    [NumberField f.π.F] [Algebra f.π.F ℂ] [Nonempty (pl₀).input.Seed]
    [IsDomain (pl₀).B.ring]
    [Module.Finite (Localization.Away r.P.d) (r.P.Cover (pl₀).B.ring)]
    [Module.Free (Localization.Away r.P.d) (r.P.Cover (pl₀).B.ring)]
    [Nontrivial (r.P.Cover (pl₀).B.ring)]
    [Algebra.Etale (Localization.Away r.P.d) (r.P.Cover (pl₀).B.ring)]
open IntermediateField Filter Topology
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open Marking AffinePackets Fibres SmallDivision
open OAI.NumberTheory.Transcendence.PeriodBounds.ExactCosts
open MarkedSelection MarkedTransfer Division
open SeedEstimates PricePlan OperandLetters PriceChange TourFormats.ScalarBills
open CatalogueLevels.PhysicalLayer MarkedDraws CostedLists

attribute [local instance] ListTerms.finite ListTerms.tails PacketRates.finite
attribute [local instance] TraceCharts.SpreadSheets.domain SeedRules.finite
attribute [local instance] Packet.ground Packet.tower

set_option quotPrecheck false in
/-- The level of the site and the menus. -/
local notation "C₁" => (SeedFrames.bottomProduct R.family.frames 1).val

set_option quotPrecheck false in
/-- The packet menus of all seeds. -/
local notation "Mn" => seedMenus R.lines R.family (SeedFrames.bottomProduct R.family.frames 1).val



variable (u₀ : Sol r.P.zeroPoint (r.P.Cover (pl₀).B.ring))
    (cal : StageCalibration w) (T : ScheduleTemplates) [∀ t, Nonempty ((pl₀).input.E t)]

namespace StagePayment

set_option quotPrecheck false in
local notation "ξ₀" => (algebraMap k ℂ).comp u₀.toRingHom

/-- The full source formats are the ones reserved for the calibration. -/
abbrev menu : MenuChoice (r := r) (C := C) (R := R) :=
  fun m => stageMenu cal (cal.stageSchedule T) m

set_option quotPrecheck false in
local notation "menu₀" => menu (C := C) (R := R) O w cal T

/-- Use the scalar depth fixed for each format. -/
abbrev floor : FloorChoice (r := r) (C := C) (R := R) menu₀ :=
  fun m => stageFloor cal (cal.stageSchedule T) m

/-- Reserve the weight before choosing a probe. -/
abbrev probe : ProbeChoice (r := r) (C := C) (R := R) :=
  fun m => stageProbe cal (cal.stageSchedule T) m

set_option quotPrecheck false in
local notation "floor₀" => floor (C := C) (R := R) O w cal T
set_option quotPrecheck false in
local notation "probe₀" => probe (C := C) (R := R) O w cal T

variable (lifts : ℕ+)
    (hlifts : (lifts : ℕ) = Module.finrank (Localization.Away r.P.d) (r.P.Cover (pl₀).B.ring))
    (refs : RefChoice a menu₀ floor₀ probe₀)

/-- H replay uses the physical pair chosen in this book. -/
abbrev page : PageChoice a menu₀ floor₀ probe₀ ξ₀ refs :=
  fun m ins h => w.scheduledPageTest R u₀ m ins h.1 (refs m ins h) T

/-- The ordinary test sees the actual reference at the same price.
Only the comparison with its issued shift needs admission. -/
abbrev test {a' : StageAt e} {u : RegisterAt a'} {z : LocalAt u} {q : WorkingAt z}
    (m : ModelCert r C R.lines R.family Mn C₁ q) (v : BudgetAt z) :
    OrdinaryReceipt.PhysicalTest (menu₀ m) (floor₀ m) (probe₀ m) lifts m v :=
  OrdinaryReceipt.stageTest (menu₀ m) (floor₀ m) (probe₀ m) ξ₀ lifts m T
    (fun d => StageAdmitted a menu₀ floor₀ probe₀ m d) (fun d h => refs m d h)

set_option quotPrecheck false in
local notation "test₀" => test O w u₀ cal T lifts refs

/-- The order predicates refer to exactly the same composite packet. -/
abbrev ordinary : OrdChoice (r := r) (C := C) (R := R) lifts :=
  fun m ins => OrdinaryReceipt.backedSeat (menu₀ m) (floor₀ m) (probe₀ m)
    ξ₀ lifts m (test₀ m _) ins

set_option quotPrecheck false in
local notation "page₀" => page O w u₀ cal T refs
set_option quotPrecheck false in
local notation "ordinary₀" => ordinary O w u₀ cal T lifts refs

variable (offers : OffersChoice a menu₀ floor₀ probe₀ ξ₀ lifts refs page₀)
    (records : OrdinaryChoice a menu₀ floor₀ probe₀ ξ₀ lifts ordinary₀)

set_option quotPrecheck false in
local notation "ru" => choiceRules a menu₀ floor₀ probe₀ ξ₀ lifts hlifts refs page₀
  ordinary₀ offers records

/-- Residual readings at this fixed stage. The ordinal, recorded entries,
price, H reference and common window all precede the measurement. Both
readings are on the chosen cloud with its actual paired tests. -/
def Readings : Prop :=
  StageReferencesCalibrated O w u₀ cal refs →
  ∀ {u : RegisterAt a} {z : LocalAt u} {q : WorkingAt z} {v : BudgetAt z},
    PrefixChart (pl₀).input (algebraMap k ℂ) n (pl₀).systems r C
      cal.base cal.P cal.energy cal.bound cal.extra a u →
    ∀ (m : ModelCert r C R.lines R.family Mn C₁ q) {st : SourceTerms} {tf : ScalarFormats}
      {cert : PriceCert v st tf} (ins : PriceInputs q cert),
      StageAdmitted a menu₀ floor₀ probe₀ m ins →
      (ru).GuardedReadings m
        (m.atBoth (menu₀ m) v cert.quote.reservation.count (m.commonCoeff (menu₀ m)))
        (floor₀ m) (probe₀ m) (test₀ m v) ins

set_option maxHeartbeats 400000 in
/-- Supply the payment argument of stageRules_of_choices for the actual
orders, with the chart on the very same calibration. -/
theorem stage_paid (read : Readings O w u₀ cal T lifts hlifts refs offers records)
    (hcal : StageReferencesCalibrated O w u₀ cal refs) :
    ∀ {u : RegisterAt a} {z : LocalAt u} {q : WorkingAt z} {v : BudgetAt z},
    PrefixChart (pl₀).input (algebraMap k ℂ) n (pl₀).systems r C
      cal.base cal.P cal.energy cal.bound cal.extra a u →
    ∀ (m : ModelCert r C R.lines R.family Mn C₁ q) {st : SourceTerms} {tf : ScalarFormats}
      {cert : PriceCert v st tf} (ins : PriceInputs q cert)
      (hin : StageAdmitted a menu₀ floor₀ probe₀ m ins), (ru).paid m ins hin := by
  intro u z q v chart m st tf cert ins hin
  exact (ru).paid_of_guarded m (menu₀ m) (floor₀ m) (probe₀ m) (test₀ m v) ins hin
    (fun _ _ => rfl) hin.2.1 (read hcal chart m ins hin)

end StagePayment
end
end SectionConjecture.LogBound.TorusSelection.Coverage
