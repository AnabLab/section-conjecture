import SectionConjecture.LogBound.TorusSelection.AtStageReferences
import SectionConjecture.LogBound.TorusSelection.StageSchedule
import SectionConjecture.LogBound.TorusSelection.PlanWindows
import SectionConjecture.LogBound.TorusSelection.ReservedReference

/-!
# The calibration of the registered H rows

Piece 14 of #5954. Trmark 163–220 and trchoice 407–416.
The finite matching family precedes the embedding used on the sample.
Each late register is constructed on the original sheet and has enough
precision for the comparison at every rebase of that family. Apply
`stage_calibration_covers` before pricing. For `stage_references_at_schedule`
use the same centre, desk map and marks together with its window proof.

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

section
-- Keep the cover on the prescribed centre. All the following arguments
-- work before specializing S and Y to the systems of w.toPlan.
variable {S : SeedInput w.toPlan.B ε} {Y : SeedSystems S (algebraMap k ℂ)}
variable {r : S.joint.OnCover l.sectionAtZero (fun g : e.Y => g.val) (algebraMap k ℂ)}
    {C : ArcChart l (fun g : e.Y => g.val)} {R : Y.Realization r}
variable [NumberField f.π.F] [Algebra f.π.F ℂ] [Nonempty S.Seed]
    [IsDomain w.toPlan.B.ring]
    [Module.Finite (Localization.Away r.P.d) (r.P.Cover w.toPlan.B.ring)]
    [Module.Free (Localization.Away r.P.d) (r.P.Cover w.toPlan.B.ring)]
    [Nontrivial (r.P.Cover w.toPlan.B.ring)]
    [Algebra.Etale (Localization.Away r.P.d) (r.P.Cover w.toPlan.B.ring)]
variable {menu : MenuChoice (r := r) (C := C) (R := R)}
    {floor : FloorChoice (r := r) (C := C) (R := R) menu}
    {probe : ProbeChoice (r := r) (C := C) (R := R)}

set_option maxHeartbeats 400000 in
/-- Both clauses use the point supplied to the stage rules. The first clause
compares embeddings with the actual family of priced windows. The second
clause keeps the issued rows on the original sheet. -/
def StageReferencesCalibrated (u₀ : Sol r.P.zeroPoint (r.P.Cover w.toPlan.B.ring))
    (cal : StageCalibration w) (refs : RefChoice a menu floor probe) : Prop :=
  cal.WindowsAt O w w.toPlan.B w.toPlan.δ w.toPlan.m r.P u₀ ∧
    RefChoice.AtFibre u₀ cal.loss refs

end

section

-- The choice on the original sheet needs only the reserved precision.
-- Instantiate at the actual centre, with the very same map and marks as above.
variable {K' : IntermediateField K ℂ} {B : Centre U (2 * p) K K'}
variable {S : SeedInput B ε} {Y : SeedSystems S (algebraMap k ℂ)}
variable {r : S.joint.OnCover l.sectionAtZero (fun g : e.Y => g.val) (algebraMap k ℂ)}
    {C : ArcChart l (fun g : e.Y => g.val)} {R : Y.Realization r}
variable [NumberField f.π.F] [Algebra f.π.F ℂ] [Nonempty S.Seed]
    [IsDomain B.ring]
    [Module.Finite (Localization.Away r.P.d) (r.P.Cover B.ring)]
    [Module.Free (Localization.Away r.P.d) (r.P.Cover B.ring)]
    [Nontrivial (r.P.Cover B.ring)]
    [Algebra.Etale (Localization.Away r.P.d) (r.P.Cover B.ring)]
variable {menu : MenuChoice (r := r) (C := C) (R := R)}
    {floor : FloorChoice (r := r) (C := C) (R := R) menu}
    {probe : ProbeChoice (r := r) (C := C) (R := R)}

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

variable (u₀ : Sol r.P.zeroPoint (r.P.Cover B.ring)) (cal : StageCalibration w)
    (spec : ∀ {u : RegisterAt a} {z : LocalAt u} {q : WorkingAt z} {v : BudgetAt z}
      (m : ModelCert r C R.lines R.family
        (seedMenus R.lines R.family (SeedFrames.bottomProduct R.family.frames 1).val)
        (SeedFrames.bottomProduct R.family.frames 1).val q)
      {st : SourceTerms} {tf : ScalarFormats}
      {cert : PriceCert v st tf} (ins : PriceInputs q cert) (j i : ℕ),
      m.site.Ready q j i →
      HReading.StageFrames (Ls := R.lines) (F := R.family) ins i → Prop)
    (produce : ∀ {u : RegisterAt a} {z : LocalAt u} {q : WorkingAt z} {v : BudgetAt z}
      (m : ModelCert r C R.lines R.family
        (seedMenus R.lines R.family (SeedFrames.bottomProduct R.family.frames 1).val)
        (SeedFrames.bottomProduct R.family.frames 1).val q)
      {st : SourceTerms} {tf : ScalarFormats}
      {cert : PriceCert v st tf} (ins : PriceInputs q cert),
      StageAdmitted a menu floor probe m ins →
      ∀ j, ∀ᶠ i in atTop, ∀ h : m.site.Ready q j i,
        ∃ p : HReading.StageFrames (Ls := R.lines) (F := R.family) ins i,
          p.origin = u₀ ∧ (u.band.preimage (a.r.round.k i).sqrt).len + cal.loss ≤ ins.top i ∧
            spec m ins j i h p)

set_option maxHeartbeats 400000 in
include produce in
/-- Choose the reference function once. Its fibre and the geometric
specification hold on the same selected frames, including the precise
readiness proofs used by the two bank records (trchoice 407–416). -/
theorem stage_references_with_spec :
    ∃ refs : RefChoice a menu floor probe,
      RefChoice.AtFibre u₀ cal.loss refs ∧ RefChoice.Satisfies spec refs :=
  ⟨stageReferences u₀ cal.loss spec produce,
   stageReferences_pinned u₀ cal.loss spec produce,
   stageReferences_satisfy u₀ cal.loss spec produce⟩

variable (δ : w.display.Ed.1.A →+* B.ring) (marks₀ : B.Fibre → w.display.Ed.1.Mark)

set_option maxHeartbeats 400000 in
/-- At the prices of this calibration the menu supplies the precision.
The geometric input `make` constructs a registration over the prescribed
point given that precision, before choosing the packet. Both banks can
then use its specification at the exact reference in the receipt.
At `w.toPlan.B`, `w.toPlan.δ` and `w.toPlan.m` the first two clauses are
precisely `StageReferencesCalibrated`. -/
theorem stage_references_at_schedule (T : ScheduleTemplates)
    (family : cal.WindowsAt O w B δ marks₀ r.P u₀) :
    let prices : MenuChoice (r := r) (C := C) (R := R) :=
      fun m => stageMenu cal (cal.stageSchedule T) m
    let floors : FloorChoice (r := r) (C := C) (R := R) prices :=
      fun m => stageFloor cal (cal.stageSchedule T) m
    let probes : ProbeChoice (r := r) (C := C) (R := R) :=
      fun m => stageProbe cal (cal.stageSchedule T) m
    (∀ {u : RegisterAt a} {z : LocalAt u} {q : WorkingAt z} {v : BudgetAt z}
      (m : ModelCert r C R.lines R.family
        (seedMenus R.lines R.family (SeedFrames.bottomProduct R.family.frames 1).val)
        (SeedFrames.bottomProduct R.family.frames 1).val q)
      {st : SourceTerms} {tf : ScalarFormats}
      {cert : PriceCert v st tf} (ins : PriceInputs q cert),
      StageAdmitted a prices floors probes m ins →
      ∀ j, ∀ᶠ i in atTop, ∀ h : m.site.Ready q j i,
        (u.band.preimage (a.r.round.k i).sqrt).len + cal.loss ≤ ins.top i →
        ∃ p : HReading.StageFrames (Ls := R.lines) (F := R.family) ins i,
          p.origin = u₀ ∧ spec m ins j i h p) →
    ∃ refs : RefChoice a prices floors probes,
      (cal.WindowsAt O w B δ marks₀ r.P u₀ ∧ RefChoice.AtFibre u₀ cal.loss refs) ∧
        RefChoice.Satisfies spec refs := by
  intro prices floors probes make
  suffices h : ∃ refs : RefChoice a prices floors probes,
      RefChoice.AtFibre u₀ cal.loss refs ∧ RefChoice.Satisfies spec refs by
    obtain ⟨refs, pins, read⟩ := h
    exact ⟨refs, ⟨family, pins⟩, read⟩
  refine stage_references_with_spec (menu := prices) (floor := floors) (probe := probes)
    O w u₀ cal spec ?_
  intro u z q v m st tf cert ins valid
  exact stage_produce cal (cal.stageSchedule T) m ins valid.2.1 u₀ (spec m ins)
    (make m ins valid)

end
end
end SectionConjecture.LogBound.TorusSelection.Coverage
