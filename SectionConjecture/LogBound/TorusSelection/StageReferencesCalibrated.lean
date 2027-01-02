import SectionConjecture.LogBound.TorusSelection.CalibratedFibre
import SectionConjecture.LogBound.TorusSelection.AtStageReferences
import SectionConjecture.LogBound.TorusSelection.StageSchedule
import SectionConjecture.LogBound.TorusSelection.CalibrationAtOrigin
import SectionConjecture.LogBound.TorusSelection.ReservedReference

/-!
# The calibration of the registered H rows

Piece 14 of #5954. Trmark 163–220 and trchoice 407–416.
The finite matching family precedes the embedding used on the sample.
Each late register is constructed on the original sheet and has enough
precision for the comparison at every rebase of that family. Apply
`stage_calibration_covers` before pricing and pass its last clause to
`stage_references_at_schedule` for the actual templates.

The window family comes from the integral marking and the original rank
and evaluation tests. The construction of the frames satisfying the
geometric specification remains an input to the selection theorem.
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
  {K : Type} [Field K] [Algebra (MvPolynomial (Fin f.π.a) U.C.R) K] {ε : ℝ}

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

set_option maxHeartbeats 400000 in
include overK algK constK chartK chartL in
/-- The marked desk of the selected slots is the desk of this plan.
Use its original mark at the prescribed lift and retain all the windows
for the same tests, common exponent and room (trmark 163–186). -/
theorem stage_calibration_covers (original : w.OriginalAt)
    (chosen : A.A.Calibrated A.abVar)
    (P : (pl₀).B.chart.Pullback l.sectionAtZero)
    [Module.Free (Localization.Away P.d) (P.Cover (pl₀).B.ring)]
    [Module.Finite (Localization.Away P.d) (P.Cover (pl₀).B.ring)]
    [Algebra.Etale (Localization.Away P.d) (P.Cover (pl₀).B.ring)]
    (u₀ : Sol P.zeroPoint (P.Cover (pl₀).B.ring))
    (tests : Set w.display.Ed.1.A) (fin : tests.Finite) (q : ℕ) (room : ℝ) :
    ∃ cal : StageCalibration w, cal.tests = tests ∧ cal.q = q ∧ cal.room = room ∧
      ∃ (ground : w.display.Ed.1.E →+* k) (mark : Option cal.ι → w.display.Ed.1.Mark),
        cal.Covers O w P u₀ mark ground := by
  have cover : OnMarkedCentre O w (pl₀).B (pl₀).δ (pl₀).m tests q room :=
    calibration_at_origin O w original chosen tests fin q room
  obtain ⟨cal, ground, mark, ht, hq, hr, hit⟩ := cover P u₀
  exact ⟨cal, ht, hq, hr, ground, mark, hit⟩

variable {r : (pl₀).input.joint.OnCover l.sectionAtZero (fun g : e.Y => g.val) (algebraMap k ℂ)}
    {C : ArcChart l (fun g : e.Y => g.val)} {R : (pl₀).systems.Realization r}
    [NumberField f.π.F] [Algebra f.π.F ℂ] [Nonempty (pl₀).input.Seed]
    [IsDomain (pl₀).B.ring]
    [Module.Finite (Localization.Away r.P.d) (r.P.Cover (pl₀).B.ring)]
    [Module.Free (Localization.Away r.P.d) (r.P.Cover (pl₀).B.ring)]
    [Nontrivial (r.P.Cover (pl₀).B.ring)]
    [Algebra.Etale (Localization.Away r.P.d) (r.P.Cover (pl₀).B.ring)]
    {menu : MenuChoice (r := r) (C := C) (R := R)}
    {floor : FloorChoice (r := r) (C := C) (R := R) menu}
    {probe : ProbeChoice (r := r) (C := C) (R := R)}

/-- Both clauses use the point supplied to the stage rules. The first clause
compares embeddings with the actual family of priced windows. The second
clause keeps the issued rows on the original sheet. -/
def StageReferencesCalibrated (u₀ : Sol r.P.zeroPoint (r.P.Cover (pl₀).B.ring))
    (cal : StageCalibration w) (refs : RefChoice a menu floor probe) : Prop :=
  (∃ (ground : w.display.Ed.1.E →+* k) (mark : Option cal.ι → w.display.Ed.1.Mark),
    cal.Covers O w r.P u₀ mark ground) ∧ RefChoice.AtFibre u₀ cal.loss refs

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

variable (u₀ : Sol r.P.zeroPoint (r.P.Cover (pl₀).B.ring)) (cal : StageCalibration w)
    (spec : ∀ {u : RegisterAt a} {z : LocalAt u} {q : WorkingAt z} {v : BudgetAt z}
      (m : ModelCert r C R.lines R.family Mn C₁ q) {st : SourceTerms} {tf : ScalarFormats}
      {cert : PriceCert v st tf} (ins : PriceInputs q cert) (j i : ℕ),
      m.site.Ready q j i →
      HReading.StageFrames (Ls := R.lines) (F := R.family) ins i → Prop)
    (produce : ∀ {u : RegisterAt a} {z : LocalAt u} {q : WorkingAt z} {v : BudgetAt z}
      (m : ModelCert r C R.lines R.family Mn C₁ q) {st : SourceTerms} {tf : ScalarFormats}
      {cert : PriceCert v st tf} (ins : PriceInputs q cert),
      StageAdmitted a menu floor probe m ins →
      ∀ j, ∀ᶠ i in atTop, ∀ h : m.site.Ready q j i,
        ∃ p : HReading.StageFrames (Ls := R.lines) (F := R.family) ins i,
          p.origin = u₀ ∧ (u.band.preimage (a.r.round.k i).sqrt).len + cal.loss ≤ ins.top i ∧
            spec m ins j i h p)

set_option maxHeartbeats 400000 in
/-- Use the family of windows fixed on the prescribed fibre. The same
registration that supplies the rows for the page test pays the loss on
the whole family, before any matching rebase is selected. -/
theorem stage_references_calibrated
    (family : ∃ (ground : w.display.Ed.1.E →+* k)
        (mark : Option cal.ι → w.display.Ed.1.Mark), cal.Covers O w r.P u₀ mark ground) :
    StageReferencesCalibrated O w u₀ cal (stageReferences u₀ cal.loss spec produce) :=
  ⟨family, stageReferences_pinned u₀ cal.loss spec produce⟩

set_option maxHeartbeats 400000 in
include produce in
/-- Choose the reference function once. Its calibration and the geometric
specification hold on the same selected frames, including the precise
readiness proofs used by the two bank records (trchoice 407–416). -/
theorem stage_references_with_spec
    (family : ∃ (ground : w.display.Ed.1.E →+* k)
        (mark : Option cal.ι → w.display.Ed.1.Mark), cal.Covers O w r.P u₀ mark ground) :
    ∃ refs : RefChoice a menu floor probe,
      StageReferencesCalibrated O w u₀ cal refs ∧ RefChoice.Satisfies spec refs :=
  ⟨stageReferences u₀ cal.loss spec produce,
   stage_references_calibrated O w u₀ cal spec produce family,
   stageReferences_satisfy u₀ cal.loss spec produce⟩

set_option maxHeartbeats 400000 in
/-- At the prices of this calibration the menu supplies the precision.
The geometric input `make` constructs a registration over the prescribed
point given that precision, before choosing the packet. Both banks can
then use its specification at the exact reference in the receipt. -/
theorem stage_references_at_schedule (T : ScheduleTemplates)
    (family : ∃ (ground : w.display.Ed.1.E →+* k)
        (mark : Option cal.ι → w.display.Ed.1.Mark), cal.Covers O w r.P u₀ mark ground) :
    let prices : MenuChoice (r := r) (C := C) (R := R) :=
      fun m => stageMenu cal (cal.stageSchedule T) m
    let floors : FloorChoice (r := r) (C := C) (R := R) prices :=
      fun m => stageFloor cal (cal.stageSchedule T) m
    let probes : ProbeChoice (r := r) (C := C) (R := R) :=
      fun m => stageProbe cal (cal.stageSchedule T) m
    (∀ {u : RegisterAt a} {z : LocalAt u} {q : WorkingAt z} {v : BudgetAt z}
      (m : ModelCert r C R.lines R.family Mn C₁ q) {st : SourceTerms} {tf : ScalarFormats}
      {cert : PriceCert v st tf} (ins : PriceInputs q cert),
      StageAdmitted a prices floors probes m ins →
      ∀ j, ∀ᶠ i in atTop, ∀ h : m.site.Ready q j i,
        (u.band.preimage (a.r.round.k i).sqrt).len + cal.loss ≤ ins.top i →
        ∃ p : HReading.StageFrames (Ls := R.lines) (F := R.family) ins i,
          p.origin = u₀ ∧ spec m ins j i h p) →
    ∃ refs : RefChoice a prices floors probes,
      StageReferencesCalibrated O w u₀ cal refs ∧ RefChoice.Satisfies spec refs := by
  intro prices floors probes make
  refine stage_references_with_spec (menu := prices) (floor := floors) (probe := probes)
    O w u₀ cal spec ?_ family
  intro u z q v m st tf cert ins valid
  exact stage_produce cal (cal.stageSchedule T) m ins valid.2.1 u₀ (spec m ins)
    (make m ins valid)

end
end SectionConjecture.LogBound.TorusSelection.Coverage
